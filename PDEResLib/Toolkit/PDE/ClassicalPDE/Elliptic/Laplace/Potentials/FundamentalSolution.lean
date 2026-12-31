import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Sphere
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Radial
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Invariance
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The fundamental solution of the Laplacian

Let `E` be a finite-dimensional real inner product space of dimension `n`, `Δ` Mathlib's Laplacian
and `σₙ = μHE[n - 1] (sphere 0 1)` the area of the unit sphere (`σ₂ = 2π`, `σ₃ = 4π`). The
**fundamental solution** is

  `Φ(x) = −log ‖x‖ / σ₂` (`n = 2`),  `Φ(x) = ‖x‖^{2−n} / ((n − 2) σₙ)` (`n ≠ 2`),

so `Φ(x) = −‖x‖/2` for `n = 1` and `Φ(x) = 1 / (4π ‖x‖)` for `n = 3`.

**Sign convention.** `Φ` is the fundamental solution of `−Δ`: `−ΔΦ = δ₀`, in the form
`∫_{∂B(x₀, r)} ∂_ν Φ(· − x₀) dσ = −1` (`integral_inner_gradient_fundamentalSolution_sub_sphere`),
`u(x₀) = −∫ Φ(x − x₀) Δu(x) dx` for `u ∈ C²_c` (`Green/Representation.lean`) and
`Δ(Φ ∗ f) = −f` (`Potentials/Newtonian.lean`). This is the convention of Evans, *Partial
Differential Equations*, §2.2.1; `Φ > 0` for `n ≥ 3`.

## Main results

* `PDEResLib.Laplace.fundamentalSolution`, defined through its radial profile
  `PDEResLib.Laplace.fundamentalSolutionRadial`; the explicit forms
  `fundamentalSolution_of_finrank_eq_two`, `fundamentalSolution_of_three_le_finrank`, and
  `measureReal_sphere_eq_two_pi` (`σ₂ = 2π`);
* `hasGradientAt_fundamentalSolution`, `hasGradientAt_fundamentalSolution_sub`: in every dimension,
  `∇Φ(x) = −x / (σₙ ‖x‖ⁿ)` for `x ≠ 0`;
* `contDiffOn_fundamentalSolution`, `laplacian_fundamentalSolution`,
  `harmonicOnNhd_fundamentalSolution`: `Φ` is `C^∞` and harmonic on `E ∖ {0}`, together with its
  translates and scaled translates (`laplacian_fundamentalSolution_smul_sub`);
* `integral_inner_gradient_fundamentalSolution_sub_sphere`: the flux normalisation;
* `integrableOn_fundamentalSolution_ball`, `locallyIntegrable_fundamentalSolution`: `Φ ∈ L¹_loc`.

## Implementation notes

The case `n ≠ 2` is written with the real power `‖x‖ ^ (2 - n : ℝ)`, so that the gradient
formula and the harmonicity hold in every dimension (for `n = 1` the profile is `−r/2`). Off the
origin, harmonicity is the radial Laplacian `PDEResLib.Laplace.laplacian_comp_norm`
(`Operator/Radial.lean`). Local integrability uses Mathlib's polar coordinates
`integrableOn_fun_norm_addHaar`.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The radial profile of the fundamental solution of `−Δ` on `E` (`n = dim E`,
`σₙ = μHE[n - 1] (sphere 0 1)`): `−log r / σ₂` if `n = 2`, `r^{2−n} / ((n − 2) σₙ)` otherwise. -/
def fundamentalSolutionRadial (r : ℝ) : ℝ :=
  if finrank ℝ E = 2 then
    -Real.log r / (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1)
  else
    r ^ (2 - (finrank ℝ E : ℝ)) /
      (((finrank ℝ E : ℝ) - 2) * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))

/-- **The fundamental solution of `−Δ`** on `E`: `Φ(x) = −log ‖x‖ / σ₂` for `n = 2` and
`Φ(x) = ‖x‖^{2−n} / ((n − 2) σₙ)` otherwise, normalised by `−ΔΦ = δ₀`. Its value at `0` is
irrelevant to every statement. -/
def fundamentalSolution (x : E) : ℝ := fundamentalSolutionRadial E ‖x‖

omit [FiniteDimensional ℝ E] in
/-- If `finrank ℝ E = 2`, then `fundamentalSolutionRadial E r` equals `-Real.log r / (μHE[finrank
ℝ E - 1] : Measure E).real (sphere 0 1)`. -/
theorem fundamentalSolutionRadial_of_finrank_eq_two (h : finrank ℝ E = 2) (r : ℝ) :
    fundamentalSolutionRadial E r =
      -Real.log r / (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) := by
  rw [fundamentalSolutionRadial, ite_eq_left h]

omit [FiniteDimensional ℝ E] in
/-- If `finrank ℝ E ≠ 2`, then `fundamentalSolutionRadial E r` equals `r ^ (2 - (finrank ℝ E : ℝ))
/ (((finrank ℝ E : ℝ) - 2) * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))`. -/
theorem fundamentalSolutionRadial_of_finrank_ne_two (h : finrank ℝ E ≠ 2) (r : ℝ) :
    fundamentalSolutionRadial E r = r ^ (2 - (finrank ℝ E : ℝ)) /
      (((finrank ℝ E : ℝ) - 2) * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1)) := by
  rw [fundamentalSolutionRadial, ite_eq_right h]

omit [FiniteDimensional ℝ E] in
/-- `Φ` is constant on spheres: `Φ(x − x₀) = Φ̃(ρ)` for `x ∈ ∂B(x₀, ρ)`. -/
theorem fundamentalSolution_sub_of_mem_sphere {x₀ x : E} {ρ : ℝ} (hx : x ∈ sphere x₀ ρ) :
    fundamentalSolution (x - x₀) = fundamentalSolutionRadial E ρ := by
  rw [fundamentalSolution, mem_sphere_iff_norm.mp hx]

/-- **The unit circle has length `2π`**: `σ₂ = 2π`. -/
theorem measureReal_sphere_eq_two_pi (h : finrank ℝ E = 2) :
    (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) = 2 * Real.pi := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hb := finrank_mul_measureReal_ball (0 : E) one_pos
  rw [one_mul] at hb
  rw [← hb, measureReal_def, InnerProductSpace.volume_ball, h]
  have hΓ : Real.Gamma 2 = 1 := by simp
  norm_num [Real.sq_sqrt Real.pi_pos.le, hΓ, Real.pi_pos.le]

/-- `Φ(x) = −log ‖x‖ / (2π)` in the plane. -/
theorem fundamentalSolution_of_finrank_eq_two (h : finrank ℝ E = 2) (x : E) :
    fundamentalSolution x = -Real.log ‖x‖ / (2 * Real.pi) := by
  rw [fundamentalSolution, fundamentalSolutionRadial_of_finrank_eq_two h,
    measureReal_sphere_eq_two_pi h]

omit [FiniteDimensional ℝ E] in
/-- `Φ(x) = 1 / ((n − 2) σₙ ‖x‖^{n−2})` for `n ≥ 3`. -/
theorem fundamentalSolution_of_three_le_finrank (h : 3 ≤ finrank ℝ E) (x : E) :
    fundamentalSolution x = 1 / (((finrank ℝ E : ℝ) - 2) *
      (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * ‖x‖ ^ (finrank ℝ E - 2)) := by
  rw [fundamentalSolution, fundamentalSolutionRadial_of_finrank_ne_two (by omega),
    show (2 - (finrank ℝ E : ℝ)) = -((finrank ℝ E - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring,
    Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
  field_simp

/-- `Φ > 0` off the origin for `n ≥ 3`. -/
theorem fundamentalSolution_pos (h : 3 ≤ finrank ℝ E) {x : E} (hx : x ≠ 0) :
    0 < fundamentalSolution x := by
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have h2 : (0 : ℝ) < (finrank ℝ E : ℝ) - 2 := by
    have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast h
    linarith
  have := norm_pos_iff.mpr hx
  rw [fundamentalSolution_of_three_le_finrank h]
  positivity

omit [FiniteDimensional ℝ E] in
/-- The fundamental solution of the Laplacian is measurable. -/
theorem measurable_fundamentalSolution : Measurable (fundamentalSolution : E → ℝ) := by
  unfold fundamentalSolution fundamentalSolutionRadial
  split_ifs
  · exact ((Real.measurable_log.comp measurable_norm).neg).div_const _
  · exact (measurable_norm.pow_const _).div_const _

/-! ### Derivatives -/

omit [FiniteDimensional ℝ E] in
/-- The radial derivative `Φ̃'(r) = −1 / (σₙ r^{n−1})`, `r > 0`, in every dimension `n ≥ 1`. -/
theorem hasDerivAt_fundamentalSolutionRadial (hn : 1 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fundamentalSolutionRadial E)
      (-(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * r ^ (finrank ℝ E - 1))))
      r := by
  set σ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1)
  by_cases h2 : finrank ℝ E = 2
  · have hf : fundamentalSolutionRadial E = fun s ↦ -Real.log s / σ :=
      funext (fundamentalSolutionRadial_of_finrank_eq_two h2)
    rw [hf]
    refine (((Real.hasDerivAt_log hr.ne').neg).div_const σ).congr_deriv ?_
    rw [h2, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
  · have hf : fundamentalSolutionRadial E =
        fun s ↦ s ^ (2 - (finrank ℝ E : ℝ)) / (((finrank ℝ E : ℝ) - 2) * σ) :=
      funext (fundamentalSolutionRadial_of_finrank_ne_two h2)
    rw [hf]
    refine ((Real.hasDerivAt_rpow_const (p := 2 - (finrank ℝ E : ℝ)) (Or.inl hr.ne')).div_const
      (((finrank ℝ E : ℝ) - 2) * σ)).congr_deriv ?_
    have h2' : (finrank ℝ E : ℝ) - 2 ≠ 0 := by
      intro h; apply h2; exact_mod_cast (by linarith : (finrank ℝ E : ℝ) = 2)
    have hpow : r ^ (2 - (finrank ℝ E : ℝ) - 1) = (r ^ (finrank ℝ E - 1))⁻¹ := by
      rw [show (2 - (finrank ℝ E : ℝ) - 1) = -((finrank ℝ E - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hn]; push_cast; ring, Real.rpow_neg hr.le, Real.rpow_natCast]
    rw [hpow]
    field_simp
    ring

omit [FiniteDimensional ℝ E] in
/-- `ρ ↦ ρ^{n−1} Φ̃(ρ)` is continuous on `[0, ∞)` (`n ≥ 2`): it is `−ρ log ρ / σ₂` for `n = 2`
and `ρ / ((n − 2) σₙ)` for `n ≥ 3`. -/
theorem continuousOn_pow_mul_fundamentalSolutionRadial (hn : 2 ≤ finrank ℝ E) :
    ContinuousOn (fun ρ : ℝ ↦ ρ ^ (finrank ℝ E - 1) * fundamentalSolutionRadial E ρ)
      (Ici 0) := by
  by_cases h2 : finrank ℝ E = 2
  · refine (Real.continuous_mul_log.neg.div_const
      ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))).continuousOn.congr fun ρ _ ↦ ?_
    dsimp only
    rw [fundamentalSolutionRadial_of_finrank_eq_two h2,
      show ρ ^ (finrank ℝ E - 1) = ρ by rw [h2, pow_one]]
    simp only [Pi.neg_apply]
    ring
  · refine (continuous_id.div_const (((finrank ℝ E : ℝ) - 2) *
      (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))).continuousOn.congr fun ρ hρ ↦ ?_
    dsimp only
    rcases (show 0 ≤ ρ from hρ).eq_or_lt with h0 | hpos
    · subst h0
      rw [zero_pow (by omega), zero_mul, id, zero_div]
    · rw [fundamentalSolutionRadial_of_finrank_ne_two h2, ← mul_div_assoc, ← Real.rpow_natCast,
        ← Real.rpow_add hpos, Nat.cast_sub (by omega : 1 ≤ finrank ℝ E)]
      norm_num

omit [FiniteDimensional ℝ E] in
/-- `Φ̃` is `C^∞` on `(0, ∞)`. -/
theorem contDiffAt_fundamentalSolutionRadial {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ (fundamentalSolutionRadial E) r := by
  by_cases h2 : finrank ℝ E = 2
  · rw [funext (fundamentalSolutionRadial_of_finrank_eq_two h2)]
    exact ((Real.contDiffAt_log.mpr hr).neg).div_const _
  · rw [funext (fundamentalSolutionRadial_of_finrank_ne_two h2)]
    exact (Real.contDiffAt_rpow_const_of_ne hr).div_const _

omit [FiniteDimensional ℝ E] in
/-- `Φ` is `C^∞` away from the origin. -/
theorem contDiffAt_fundamentalSolution {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fundamentalSolution : E → ℝ) x :=
  (contDiffAt_fundamentalSolutionRadial (norm_pos_iff.mpr hx).ne').comp x (contDiffAt_norm ℝ hx)

omit [FiniteDimensional ℝ E] in
/-- `Φ` is `C^∞` on `E ∖ {0}`. -/
theorem contDiffOn_fundamentalSolution :
    ContDiffOn ℝ ∞ (fundamentalSolution : E → ℝ) {x | x ≠ 0} := fun _ hx ↦
  (contDiffAt_fundamentalSolution hx).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
/-- `Φ(· − x₀)` is `C^∞` on `E ∖ {x₀}`. -/
theorem contDiffOn_fundamentalSolution_sub (x₀ : E) :
    ContDiffOn ℝ ∞ (fun y : E ↦ fundamentalSolution (y - x₀)) {y | y ≠ x₀} := fun y hy ↦ by
  have hA : ContDiffAt ℝ ∞ (fun z : E ↦ z - x₀) y := contDiffAt_id.sub contDiffAt_const
  exact (ContDiffAt.comp (g := fundamentalSolution) (f := fun z : E ↦ z - x₀) y
    (contDiffAt_fundamentalSolution (sub_ne_zero.mpr (show y ≠ x₀ from hy))) hA).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
/-- The scaled translate `y ↦ Φ(c • (y − p))` is `C^∞` at every `x` with `c • (x − p) ≠ 0`. -/
theorem contDiffAt_fundamentalSolution_smul_sub {c : ℝ} {x p : E} (h : c • (x - p) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E ↦ fundamentalSolution (c • (y - p))) x := by
  have hA : ContDiffAt ℝ ∞ (fun z : E ↦ c • (z - p)) x :=
    (contDiffAt_id.sub contDiffAt_const).const_smul c
  exact ContDiffAt.comp (g := fundamentalSolution) x (contDiffAt_fundamentalSolution h) hA

/-- **Gradient of the fundamental solution** (every dimension): `∇Φ(x) = −x / (σₙ ‖x‖ⁿ)` for
`x ≠ 0`. -/
theorem hasGradientAt_fundamentalSolution {x : E} (hx : x ≠ 0) :
    HasGradientAt (fundamentalSolution : E → ℝ)
      (-(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * ‖x‖ ^ finrank ℝ E)) • x)
      x := by
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv : (-(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) *
      ‖x‖ ^ (finrank ℝ E - 1))) / ‖x‖) • x =
      -(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * ‖x‖ ^ finrank ℝ E)) • x := by
    rw [show ‖x‖ ^ finrank ℝ E = ‖x‖ ^ (finrank ℝ E - 1) * ‖x‖ by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
    congr 1
    field_simp
  rw [← hv]
  exact hasGradientAt_comp_norm hx (hasDerivAt_fundamentalSolutionRadial hn hr)

/-- `∇ₓ Φ(x − x₀) = −(x − x₀) / (σₙ ‖x − x₀‖ⁿ)` for `x ≠ x₀`. -/
theorem hasGradientAt_fundamentalSolution_sub {x₀ x : E} (hx : x ≠ x₀) :
    HasGradientAt (fun y : E ↦ fundamentalSolution (y - x₀))
      (-(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * ‖x - x₀‖ ^ finrank ℝ E)) •
        (x - x₀)) x := by
  have h := (hasGradientAt_fundamentalSolution (sub_ne_zero.mpr hx)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).sub_const x₀)
  rw [hasGradientAt_iff_hasFDerivAt]
  exact h

/-- If `x ≠ x₀`, then the gradient of `(fun y : E ↦ fundamentalSolution (y - x₀))` at `x` equals
`-(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * ‖x - x₀‖ ^ finrank ℝ E)) • (x -
x₀)`. -/
theorem gradient_fundamentalSolution_sub {x₀ x : E} (hx : x ≠ x₀) :
    gradient (fun y : E ↦ fundamentalSolution (y - x₀)) x =
      -(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * ‖x - x₀‖ ^ finrank ℝ E)) •
        (x - x₀) :=
  (hasGradientAt_fundamentalSolution_sub hx).gradient

/-! ### Harmonicity -/

/-- **Harmonicity of the fundamental solution off the origin** (every dimension):
`ΔΦ(x) = 0` for `x ≠ 0`. -/
theorem laplacian_fundamentalSolution {x : E} (hx : x ≠ 0) :
    Δ (fundamentalSolution : E → ℝ) x = 0 := by
  have : Nontrivial E := ⟨⟨x, 0, hx⟩⟩
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set σ := (μHE[finrank ℝ E - 1] : Measure E).real (sphere (0 : E) 1) with hσdef
  have hσ : 0 < σ := measureReal_sphere_pos 0 one_pos
  obtain ⟨k, hk⟩ : ∃ k, finrank ℝ E = k + 1 := ⟨finrank ℝ E - 1, by omega⟩
  have hd1 : ∀ s : ℝ, 0 < s → HasDerivAt (fundamentalSolutionRadial E) (-(σ * s ^ k)⁻¹) s :=
    fun s hs ↦ by
      have h := hasDerivAt_fundamentalSolutionRadial hn hs
      rw [show s ^ (finrank ℝ E - 1) = s ^ k by rw [hk, Nat.add_sub_cancel], one_div] at h
      exact h
  have hd : deriv (fundamentalSolutionRadial E) =ᶠ[𝓝 ‖x‖] fun s ↦ -(σ * s ^ k)⁻¹ := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact (hd1 s hs).deriv
  have hd2 : HasDerivAt (fun s ↦ -(σ * s ^ k)⁻¹)
      (-(-(σ * ((k : ℝ) * ‖x‖ ^ (k - 1))) / (σ * ‖x‖ ^ k) ^ 2)) ‖x‖ :=
    (((hasDerivAt_pow k ‖x‖).const_mul σ).fun_inv (by positivity)).fun_neg
  change Δ (fun y : E ↦ fundamentalSolutionRadial E ‖y‖) x = 0
  rw [laplacian_comp_norm hx (contDiffAt_infty.mp (contDiffAt_fundamentalSolutionRadial hr.ne') 2),
    hd.deriv_eq, hd2.deriv, (hd1 _ hr).deriv, hk]
  push_cast
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp
    ring

/-- `Φ` is harmonic on `E ∖ {0}`. -/
theorem harmonicOnNhd_fundamentalSolution :
    HarmonicOnNhd (fundamentalSolution : E → ℝ) {x | x ≠ 0} := fun _ hx ↦
  ⟨contDiffAt_infty.mp (contDiffAt_fundamentalSolution hx) 2, by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact laplacian_fundamentalSolution hy⟩

/-- The scaled translate `y ↦ Φ(c • (y − p))` is harmonic at every `x` with `c • (x − p) ≠ 0`. -/
theorem laplacian_fundamentalSolution_smul_sub {c : ℝ} {x p : E} (h : c • (x - p) ≠ 0) :
    Δ (fun y : E ↦ fundamentalSolution (c • (y - p))) x = 0 := by
  have hc : c ≠ 0 := fun hc ↦ h (by rw [hc, zero_smul])
  have h1 := laplacian_comp_add_right (fun z : E ↦ fundamentalSolution (c • z)) (-p) x
  simp only [← sub_eq_add_neg] at h1
  rw [h1, laplacian_comp_const_smul _ hc, laplacian_fundamentalSolution h, mul_zero]

/-- **Harmonicity of the translates**: `Δₓ Φ(x − x₀) = 0` for `x ≠ x₀`. -/
theorem laplacian_fundamentalSolution_sub {x₀ x : E} (hx : x ≠ x₀) :
    Δ (fun y : E ↦ fundamentalSolution (y - x₀)) x = 0 := by
  simpa using laplacian_fundamentalSolution_smul_sub (c := 1) (p := x₀)
    (by simpa [sub_eq_zero] using hx)

/-! ### The flux normalisation -/

/-- On `∂B(x₀, r)`, `⟪∇Φ(x − x₀), (x − x₀)/r⟫ = −1/(σₙ rⁿ⁻¹)`. -/
theorem inner_gradient_fundamentalSolution_sub_normal {x₀ x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ sphere x₀ r) :
    ⟪gradient (fun y : E ↦ fundamentalSolution (y - x₀)) x, r⁻¹ • (x - x₀)⟫ =
      -(1 / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * r ^ (finrank ℝ E - 1))) := by
  have hxr : ‖x - x₀‖ = r := mem_sphere_iff_norm.mp hx
  have hx' : x ≠ x₀ := fun h ↦ by rw [h, sub_self, norm_zero] at hxr; exact hr.ne hxr
  have : Nontrivial E := ⟨⟨x - x₀, 0, sub_ne_zero.mpr hx'⟩⟩
  have hn : 1 ≤ finrank ℝ E := finrank_pos
  rw [gradient_fundamentalSolution_sub hx', real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hxr,
    show r ^ finrank ℝ E = r ^ (finrank ℝ E - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hn]]
  field_simp

/-- **Flux of the fundamental solution through spheres**:
`∫_{∂B(x₀, r)} ⟪∇Φ(x − x₀), ν⟫ dσ = −1` (so `−ΔΦ = δ₀`). -/
theorem integral_inner_gradient_fundamentalSolution_sub_sphere [Nontrivial E] (x₀ : E) {r : ℝ}
    (hr : 0 < r) :
    ∫ x in sphere x₀ r, ⟪gradient (fun y : E ↦ fundamentalSolution (y - x₀)) x, r⁻¹ • (x - x₀)⟫
      ∂μHE[finrank ℝ E - 1] = -1 := by
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet
    (fun x hx ↦ inner_gradient_fundamentalSolution_sub_normal hr hx), setIntegral_const,
    smul_eq_mul, measureReal_sphere_eq_mul _ x₀ hr]
  have := pow_pos hr (finrank ℝ E - 1)
  field_simp

/-! ### Local integrability -/

/-- `Φ` is integrable on balls about the origin. -/
theorem integrableOn_fundamentalSolution_ball (R : ℝ) :
    IntegrableOn (fundamentalSolution : E → ℝ) (ball 0 R) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hc : (fundamentalSolution : E → ℝ) = fun _ ↦ fundamentalSolution (0 : E) :=
      funext fun x ↦ by rw [Subsingleton.elim x 0]
    rw [hc]
    exact integrableOn_const measure_ball_lt_top.ne
  refine (integrableOn_fun_norm_addHaar (E := E) volume
    (f := fundamentalSolutionRadial E)).mpr ?_
  by_cases h2 : finrank ℝ E = 2
  · have heq : EqOn
        (fun y : ℝ ↦ -(y * Real.log y) / (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))
        (fun y ↦ y ^ (finrank ℝ E - 1) • fundamentalSolutionRadial E y) (Ioo 0 R) :=
      fun y _ ↦ by
        dsimp only
        rw [fundamentalSolutionRadial_of_finrank_eq_two h2, smul_eq_mul,
          show y ^ (finrank ℝ E - 1) = y by rw [h2, pow_one]]
        ring
    refine IntegrableOn.congr_fun ?_ heq measurableSet_Ioo
    exact ((Real.continuous_mul_log.neg.div_const _).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  · have hn : 1 ≤ finrank ℝ E := finrank_pos
    have heq : EqOn (fun y : ℝ ↦ y / (((finrank ℝ E : ℝ) - 2) *
          (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1)))
        (fun y ↦ y ^ (finrank ℝ E - 1) • fundamentalSolutionRadial E y) (Ioo 0 R) :=
      fun y hy ↦ by
        dsimp only
        rw [fundamentalSolutionRadial_of_finrank_ne_two h2, smul_eq_mul, ← mul_div_assoc,
          ← Real.rpow_natCast, ← Real.rpow_add hy.1, Nat.cast_sub hn]
        norm_num
    refine IntegrableOn.congr_fun ?_ heq measurableSet_Ioo
    exact ((continuous_id.div_const _).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

/-- `Φ(· − x₀)` is integrable on `B(x₀, R)`. -/
theorem integrableOn_fundamentalSolution_sub_ball (x₀ : E) (R : ℝ) :
    IntegrableOn (fun x : E ↦ fundamentalSolution (x - x₀)) (ball x₀ R) := by
  have h := (measurePreserving_sub_right volume x₀).integrableOn_comp_preimage
    (measurableEmbedding_subRight x₀) (f := fundamentalSolution) (s := ball (0 : E) R)
  have hpre : (fun x : E ↦ x - x₀) ⁻¹' ball (0 : E) R = ball x₀ R := by
    ext y
    simp [dist_eq_norm]
  rw [hpre] at h
  exact h.mpr (integrableOn_fundamentalSolution_ball R)

/-- **`Φ` is locally integrable.** -/
theorem locallyIntegrable_fundamentalSolution :
    LocallyIntegrable (fundamentalSolution : E → ℝ) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨R, -, hKR⟩ := hK.isBounded.subset_ball_lt 0 (0 : E)
  exact (integrableOn_fundamentalSolution_ball R).mono_set hKR

/-- **Local integrability of the kernel against bounded data**: `Φ(· − x₀) f` is integrable on
`B(x₀, R)` whenever `f` is continuous on the closed ball. -/
theorem integrableOn_fundamentalSolution_sub_mul (x₀ : E) (R : ℝ) {f : E → ℝ}
    (hf : ContinuousOn f (closedBall x₀ R)) :
    IntegrableOn (fun x ↦ fundamentalSolution (x - x₀) * f x) (ball x₀ R) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hf
  have hΦ := integrableOn_fundamentalSolution_sub_ball x₀ R
  refine Integrable.mono' (hΦ.norm.mul_const M) ?_ ?_
  · exact hΦ.aestronglyMeasurable.mul
      ((hf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
  · refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM x (ball_subset_closedBall hx)) (norm_nonneg _)

end PDEResLib.Laplace
