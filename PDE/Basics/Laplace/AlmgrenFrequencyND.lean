import PDE.Basics.Laplace.RellichPohozaevND
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Almgren's frequency function for harmonic functions in every dimension

On the divergence-theorem model space `EN m = ℝᵐ × ℝ` (Euclidean `ℝⁿ`, `n = m + 1 ≥ 2`) and for a
harmonic `u` on an open set `U ⊇ B̄(0,R)` we study, for `0 < r < R`,

* `dirichletEnergy u r = D(r) = ∫_{B(0,r)} |∇u|²`,
* `sphereL2 u r = H(r) = ∫_{∂B(0,r)} u² dS`,
* `frequency u r = N(r) = r D(r) / H(r)` (**Almgren's frequency function**),

and prove

* `dirichletEnergy_eq_flux`: `D(r) = ∫_{∂B(0,r)} u u_r dS` (Green's first identity);
* `hasDerivAt_dirichletEnergy`: `D'(r) = ∫_{∂B(0,r)} |∇u|² dS`;
* `rellich_sphere`: `r D'(r) = (n − 2) D(r) + 2 r ∫_{∂B(0,r)} u_r² dS` (Rellich's identity);
* `hasDerivAt_sphereL2`: `H'(r) = ((n − 1)/r) H(r) + 2 ∫_{∂B(0,r)} u u_r dS
  = ((n − 1)/r) H(r) + 2 D(r)`, so `H' ≥ 0`;
* `sq_integral_mul_le`: the Cauchy–Schwarz inequality `(∫ fg)² ≤ (∫ f²)(∫ g²)`;
* `hasDerivAt_frequency`: `N'(r) = (2r/H²) [H ∫ u_r² − D²] ≥ 0` wherever `H(r) ≠ 0`
  (`frequency_deriv_nonneg`) — **Almgren's monotonicity formula**;
* `sphereL2_ge_of_frequency_le`: the growth bound `H(r) ≥ H(b) (r/b)^{n−1+2N(b)}` for `r ≤ b`;
* `sphereL2_pos`: if `u ≢ 0` on `B(0,R)` then `H(r) > 0` for every `0 < r < R` (a
  frequency-function proof of unique continuation on balls), and its consequences
  `eqOn_ball_of_eqOn_ball` (vanishing on a small ball propagates to the whole ball) and
  `exists_ne_zero_on_ball_of_preconnected` (a harmonic function which is not identically zero on a
  connected open set is not identically zero on any ball inside it).

Notation: `laplacian = div ∘ gradient` is the Laplacian of `GeneralizedDivergenceStandalone`
(equal to Mathlib's `Δ`), `μHE[m]` the surface measure on spheres, `u_r = ⟪∇u(x), x/r⟫`.
-/

namespace GeneralizedDivergenceStandalone

namespace FrequencyND

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ}

/-! ### The three quantities -/

/-- The Dirichlet energy `D(r) = ∫_{B(0,r)} |∇u|²`. -/
noncomputable def dirichletEnergy (u : EN m → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : EN m) r, ‖gradient u x‖ ^ 2

/-- The boundary `L²` mass `H(r) = ∫_{∂B(0,r)} u² dS`. -/
noncomputable def sphereL2 (u : EN m → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Metric.sphere (0 : EN m) r, u x ^ 2 ∂μHE[m]

/-- **Almgren's frequency function** `N(r) = r D(r) / H(r)`. -/
noncomputable def frequency (u : EN m → ℝ) (r : ℝ) : ℝ :=
  r * dirichletEnergy u r / sphereL2 u r

/-- The boundary integral of `u u_r`, `u_r = ⟪∇u, x/r⟫`. -/
noncomputable def fluxUUr (u : EN m → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Metric.sphere (0 : EN m) r, u x * ⟪gradient u x, (1 / r) • x⟫ ∂μHE[m]

/-- The boundary integral of `u_r²`. -/
noncomputable def sphereUrSq (u : EN m → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Metric.sphere (0 : EN m) r, ⟪gradient u x, (1 / r) • x⟫ ^ 2 ∂μHE[m]

theorem sphereL2_nonneg (u : EN m → ℝ) (r : ℝ) : 0 ≤ sphereL2 u r :=
  setIntegral_nonneg (MeanValueND.measurableSet_sphere' 0 r) fun x _ => sq_nonneg (u x)

theorem dirichletEnergy_nonneg (u : EN m → ℝ) (r : ℝ) : 0 ≤ dirichletEnergy u r :=
  setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ => sq_nonneg _

theorem sphereUrSq_nonneg (u : EN m → ℝ) (r : ℝ) : 0 ≤ sphereUrSq u r :=
  setIntegral_nonneg (MeanValueND.measurableSet_sphere' 0 r) fun _ _ => sq_nonneg _

/-! ### Integrability on spheres -/

section Integrability

variable {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u U)
  {r : ℝ} (hr : 0 < r) (hU' : Metric.closedBall (0 : EN m) r ⊆ U)
include hU hu hr hU'

omit hU hr in
theorem continuousOn_u_sphere : ContinuousOn u (Metric.sphere (0 : EN m) r) :=
  (hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuousOn.mono
    (Metric.sphere_subset_closedBall.trans hU')

omit hr in
theorem continuousOn_ur_sphere :
    ContinuousOn (fun x => ⟪gradient u x, (1 / r) • x⟫) (Metric.sphere (0 : EN m) r) := by
  have hGc : ContinuousOn (fun y => gradient u y) (Metric.sphere (0 : EN m) r) :=
    (contDiffOn_gradient hU hu).continuousOn.mono (Metric.sphere_subset_closedBall.trans hU')
  have hν : Continuous (fun x : EN m => (1 / r) • x) := by fun_prop
  exact hGc.inner hν.continuousOn

theorem integrableOn_sq_sphere (hm : 0 < m) :
    IntegrableOn (fun x => u x ^ 2) (Metric.sphere (0 : EN m) r) μHE[m] :=
  MeanValueND.integrableOn_sphere_of_continuousOn hm 0 hr
    ((continuousOn_u_sphere hu hU').pow 2)

theorem integrableOn_ur_sq_sphere (hm : 0 < m) :
    IntegrableOn (fun x => ⟪gradient u x, (1 / r) • x⟫ ^ 2) (Metric.sphere (0 : EN m) r) μHE[m] :=
  MeanValueND.integrableOn_sphere_of_continuousOn hm 0 hr
    ((continuousOn_ur_sphere hU hu hU').pow 2)

theorem integrableOn_u_mul_ur_sphere (hm : 0 < m) :
    IntegrableOn (fun x => u x * ⟪gradient u x, (1 / r) • x⟫) (Metric.sphere (0 : EN m) r) μHE[m] :=
  MeanValueND.integrableOn_sphere_of_continuousOn hm 0 hr
    ((continuousOn_u_sphere hu hU').mul (continuousOn_ur_sphere hU hu hU'))

end Integrability

/-! ### Green's identity: `D(r) = ∫_{∂B} u u_r` -/

/-- **Green's first identity for a harmonic function on a ball**:
`∫_{B(0,r)} |∇u|² = ∫_{∂B(0,r)} u u_r dS`. -/
theorem dirichletEnergy_eq_flux (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    dirichletEnergy u r = fluxUUr u r := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hgreen := BallND.green_first_identity_ball hm (0 : EN m) hr hU hU' hu1 hu
  have hl : ∫ x in Metric.ball (0 : EN m) r, (u x * laplacian u x + ⟪gradient u x, gradient u x⟫)
      = ∫ x in Metric.ball (0 : EN m) r, ‖gradient u x‖ ^ 2 := by
    refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
    show u x * laplacian u x + ⟪gradient u x, gradient u x⟫ = ‖gradient u x‖ ^ 2
    rw [hharm x (hU' (Metric.ball_subset_closedBall hx)), mul_zero, zero_add,
      real_inner_self_eq_norm_sq]
  unfold dirichletEnergy fluxUUr
  rw [← hl, hgreen]
  simp only [sub_zero]

/-! ### Derivatives of `D` and `H` -/

/-- `D'(r) = ∫_{∂B(0,r)} |∇u|² dS`. -/
theorem hasDerivAt_dirichletEnergy (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {R : ℝ} (hU' : Metric.closedBall (0 : EN m) R ⊆ U) {r : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (dirichletEnergy u)
      (∫ x in Metric.sphere (0 : EN m) r, ‖gradient u x‖ ^ 2 ∂μHE[m]) r :=
  PohozaevND.hasDerivAt_integral_ball hm hU hU' ((contDiffOn_gradient hU hu).norm_sq ℝ) hr hrR

/-- **Rellich's identity** in the form `r ∫_{∂B} |∇u|² = (n − 2) D(r) + 2 r ∫_{∂B} u_r²`. -/
theorem rellich_sphere (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    r * ∫ x in Metric.sphere (0 : EN m) r, ‖gradient u x‖ ^ 2 ∂μHE[m]
      = ((m : ℝ) - 1) * dirichletEnergy u r + 2 * r * sphereUrSq u r := by
  have h := PohozaevND.pohozaev_ball_split hm hU hu hharm hr hU'
  unfold dirichletEnergy sphereUrSq
  linarith

/-- **Derivative of the boundary `L²` mass**:
`H'(r) = ((n−1)/r) H(r) + 2 ∫_{∂B(0,r)} u u_r dS`. -/
theorem hasDerivAt_sphereL2 (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {R : ℝ} (hU' : Metric.closedBall (0 : EN m) R ⊆ U) {r : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (sphereL2 u) ((m : ℝ) / r * sphereL2 u r + 2 * fluxUUr u r) r := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hsq : ContDiffOn ℝ 1 (fun x => u x ^ 2) U := hu1.pow 2
  set ψ := MeanValueND.sphericalMean (fun x => u x ^ 2) (0 : EN m) with hψ_def
  have hψ : HasDerivAt ψ
      (∫ ω in Metric.sphere (0 : EN m) 1, fderiv ℝ (fun x => u x ^ 2) (0 + r • ω) ω ∂μHE[m]) r :=
    MeanValueND.hasDerivAt_sphericalMean hm hU hU' hsq (by rw [abs_of_pos hr]; exact hrR)
  have hpow : HasDerivAt (fun ρ : ℝ => ρ ^ m) ((m : ℝ) * r ^ (m - 1)) r := hasDerivAt_pow m r
  have hprod := hpow.mul hψ
  have hev : sphereL2 u =ᶠ[𝓝 r] fun ρ => ρ ^ m * ψ ρ := by
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact MeanValueND.integral_sphere_eq_sphericalMean (fun x => u x ^ 2) 0 hρ
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  -- the integrand of `ψ'`
  have hkey : ∀ ω ∈ Metric.sphere (0 : EN m) 1,
      fderiv ℝ (fun x => u x ^ 2) (0 + r • ω) ω
        = 2 * (u (0 + r • ω) * ⟪gradient u (0 + r • ω), (1 / r) • (0 + r • ω)⟫) := by
    intro ω hω
    have hmem : (0 : EN m) + r • ω ∈ U :=
      hU' (MeanValueND.add_smul_mem_closedBall 0 hω (by rw [abs_of_pos hr]; exact hrR.le))
    have hdu : DifferentiableAt ℝ u (0 + r • ω) := differentiableAt_of_contDiffOn hU hu1 hmem
    have h1 : (fun x => u x ^ 2) = fun x => u x * u x := funext fun x => sq (u x)
    rw [h1, fderiv_fun_mul hdu hdu, inner_gradient_apply]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      zero_add, smul_smul, one_div_mul_cancel hr.ne', one_smul]
    ring
  have hψ' : ∫ ω in Metric.sphere (0 : EN m) 1, fderiv ℝ (fun x => u x ^ 2) (0 + r • ω) ω ∂μHE[m]
      = 2 * ∫ ω in Metric.sphere (0 : EN m) 1,
          u (0 + r • ω) * ⟪gradient u (0 + r • ω), (1 / r) • (0 + r • ω)⟫ ∂μHE[m] := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (MeanValueND.measurableSet_sphere' 0 1) hkey
  have hI : fluxUUr u r = r ^ m * ∫ ω in Metric.sphere (0 : EN m) 1,
      u (0 + r • ω) * ⟪gradient u (0 + r • ω), (1 / r) • (0 + r • ω)⟫ ∂μHE[m] :=
    MeanValueND.integral_sphere_dil 0 hr (fun x => u x * ⟪gradient u x, (1 / r) • x⟫)
  have hH : sphereL2 u r = r ^ m * ψ r :=
    MeanValueND.integral_sphere_eq_sphericalMean (fun x => u x ^ 2) 0 hr
  rw [hψ', hI, hH]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- `H' ≥ 0`: the derivative of the boundary `L²` mass of a harmonic function is
`((n−1)/r) H(r) + 2 D(r) ≥ 0`. -/
theorem hasDerivAt_sphereL2_of_harmonic (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {R : ℝ}
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    HasDerivAt (sphereL2 u) ((m : ℝ) / r * sphereL2 u r + 2 * dirichletEnergy u r) r := by
  have h := hasDerivAt_sphereL2 hm hU hu hU' hr hrR
  rwa [← dirichletEnergy_eq_flux hm hU hu hharm hr
    ((Metric.closedBall_subset_closedBall hrR.le).trans hU')] at h

theorem sphereL2_deriv_nonneg (hm : 0 < m) {u : EN m → ℝ} {r : ℝ} (hr : 0 < r) :
    0 ≤ (m : ℝ) / r * sphereL2 u r + 2 * dirichletEnergy u r := by
  have h1 := sphereL2_nonneg u r
  have h2 := dirichletEnergy_nonneg u r
  have h3 : 0 ≤ (m : ℝ) / r := div_nonneg (Nat.cast_nonneg m) hr.le
  positivity

/-! ### Cauchy–Schwarz -/

/-- **Cauchy–Schwarz inequality for integrals**: `(∫ f g)² ≤ (∫ f²)(∫ g²)`. -/
theorem sq_integral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, f x * g x ∂μ
  set C := ∫ x, g x ^ 2 ∂μ
  have h : ∀ t : ℝ, 0 ≤ A * (t * t) + (-2 * B) * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have heq : (fun x => (t * f x - g x) ^ 2)
        = fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 :=
      funext fun x => by ring
    have hi1 : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf.const_mul _).sub (hfg.const_mul _)
    have e1 : ∫ x, ((t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2) ∂μ
        = (∫ x, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) ∂μ) + ∫ x, g x ^ 2 ∂μ :=
      integral_add hi1 hg
    have e2 : ∫ x, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) ∂μ
        = (∫ x, t ^ 2 * f x ^ 2 ∂μ) - ∫ x, 2 * t * (f x * g x) ∂μ :=
      integral_sub (hf.const_mul _) (hfg.const_mul _)
    have e3 : ∫ x, t ^ 2 * f x ^ 2 ∂μ = t ^ 2 * A := integral_const_mul _ _
    have e4 : ∫ x, 2 * t * (f x * g x) ∂μ = 2 * t * B := integral_const_mul _ _
    rw [heq, e1, e2, e3, e4] at hnn
    nlinarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

/-- Cauchy–Schwarz on the sphere: `(∫_{∂B} u u_r)² ≤ H(r) ∫_{∂B} u_r²`. -/
theorem sq_fluxUUr_le (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {r : ℝ} (hr : 0 < r) (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    fluxUUr u r ^ 2 ≤ sphereL2 u r * sphereUrSq u r :=
  sq_integral_mul_le (integrableOn_sq_sphere hU hu hr hU' hm)
    (integrableOn_ur_sq_sphere hU hu hr hU' hm) (integrableOn_u_mul_ur_sphere hU hu hr hU' hm)

/-- `D(r)² ≤ H(r) ∫_{∂B} u_r²` for harmonic `u`. -/
theorem sq_dirichletEnergy_le (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    dirichletEnergy u r ^ 2 ≤ sphereL2 u r * sphereUrSq u r := by
  rw [dirichletEnergy_eq_flux hm hU hu hharm hr hU']
  exact sq_fluxUUr_le hm hU hu hr hU'

/-! ### Almgren's monotonicity formula -/

/-- **Derivative of the frequency function**: wherever `H(r) ≠ 0`,
`N'(r) = (2r / H(r)²) (H(r) ∫_{∂B} u_r² − D(r)²)`. -/
theorem hasDerivAt_frequency (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {R : ℝ}
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hH : sphereL2 u r ≠ 0) :
    HasDerivAt (frequency u)
      (2 * r / sphereL2 u r ^ 2 * (sphereL2 u r * sphereUrSq u r - dirichletEnergy u r ^ 2)) r := by
  have hUr : Metric.closedBall (0 : EN m) r ⊆ U :=
    (Metric.closedBall_subset_closedBall hrR.le).trans hU'
  have hD := hasDerivAt_dirichletEnergy hm hU hu hU' hr hrR
  have hH' := hasDerivAt_sphereL2_of_harmonic hm hU hu hharm hU' hr hrR
  have hrD := (hasDerivAt_id r).mul hD
  have hdiv := hrD.div hH' hH
  have hfreq : frequency u = fun ρ => ρ * dirichletEnergy u ρ / sphereL2 u ρ := rfl
  rw [hfreq]
  refine hdiv.congr_deriv ?_
  have hrel := rellich_sphere hm hU hu hharm hr hUr
  set S₁ := ∫ x in Metric.sphere (0 : EN m) r, ‖gradient u x‖ ^ 2 ∂μHE[m]
  set D := dirichletEnergy u r
  set H := sphereL2 u r
  set Q := sphereUrSq u r
  simp only [Pi.mul_apply, id_eq]
  field_simp
  linear_combination H * hrel

/-- **Almgren's monotonicity formula**: `N'(r) ≥ 0`. -/
theorem frequency_deriv_nonneg (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ} (hr : 0 < r)
    (hU' : Metric.closedBall (0 : EN m) r ⊆ U) :
    0 ≤ 2 * r / sphereL2 u r ^ 2 * (sphereL2 u r * sphereUrSq u r - dirichletEnergy u r ^ 2) := by
  have h := sq_dirichletEnergy_le hm hU hu hharm hr hU'
  have h1 : 0 ≤ 2 * r / sphereL2 u r ^ 2 := by positivity
  exact mul_nonneg h1 (sub_nonneg.mpr h)

/-! ### Monotonicity of the frequency and the growth bound -/

/-- `N` is monotone on `[a, b]` whenever `H > 0` there. -/
theorem frequency_monotoneOn (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {R : ℝ}
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R)
    (hH : ∀ r ∈ Icc a b, 0 < sphereL2 u r) :
    MonotoneOn (frequency u) (Icc a b) := by
  have hderiv : ∀ r ∈ Icc a b, HasDerivAt (frequency u)
      (2 * r / sphereL2 u r ^ 2 * (sphereL2 u r * sphereUrSq u r - dirichletEnergy u r ^ 2)) r :=
    fun r hr => hasDerivAt_frequency hm hU hu hharm hU' (ha.trans_le hr.1) (hr.2.trans_lt hbR)
      (hH r hr).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun r hr => (hderiv r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    fun r hr => ?_
  have hr' := interior_subset hr
  rw [(hderiv r hr').deriv]
  exact frequency_deriv_nonneg hm hU hu hharm (ha.trans_le hr'.1)
    ((Metric.closedBall_subset_closedBall (hr'.2.trans hbR.le)).trans hU')

/-- **Growth bound from the frequency**: if `H > 0` on `[a, b]` then for `r ∈ [a, b]`
`H(r) ≥ H(b) (r/b)^{(n−1) + 2 N(b)}`. -/
theorem sphereL2_ge_of_frequency_le (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {R : ℝ}
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R)
    (hH : ∀ r ∈ Icc a b, 0 < sphereL2 u r) :
    ∀ r ∈ Icc a b,
      sphereL2 u b * (r / b) ^ ((m : ℝ) + 2 * frequency u b) ≤ sphereL2 u r := by
  intro r hr
  have hmono := frequency_monotoneOn hm hU hu hharm hU' ha hab hbR hH
  have hb : 0 < b := ha.trans_le hab
  have hHb := hH b ⟨hab, le_rfl⟩
  -- `φ(ρ) = log H(ρ) − β log ρ` is antitone on `[a, b]`
  set φ : ℝ → ℝ := fun ρ => Real.log (sphereL2 u ρ) - ((m : ℝ) + 2 * frequency u b) * Real.log ρ
    with hφ
  have hderiv : ∀ ρ ∈ Icc a b, HasDerivAt φ
      (((m : ℝ) / ρ * sphereL2 u ρ + 2 * dirichletEnergy u ρ) / sphereL2 u ρ
        - ((m : ℝ) + 2 * frequency u b) * ρ⁻¹) ρ := by
    intro ρ hρ
    have hρpos : 0 < ρ := ha.trans_le hρ.1
    have h1 := (hasDerivAt_sphereL2_of_harmonic hm hU hu hharm hU' hρpos
      (hρ.2.trans_lt hbR)).log (hH ρ hρ).ne'
    have h2 := (Real.hasDerivAt_log hρpos.ne').const_mul ((m : ℝ) + 2 * frequency u b)
    have h3 := h1.sub h2
    exact h3
  have hnonpos : ∀ ρ ∈ Icc a b,
      ((m : ℝ) / ρ * sphereL2 u ρ + 2 * dirichletEnergy u ρ) / sphereL2 u ρ
        - ((m : ℝ) + 2 * frequency u b) * ρ⁻¹ ≤ 0 := by
    intro ρ hρ
    have hρpos : 0 < ρ := ha.trans_le hρ.1
    have hHρ := hH ρ hρ
    have hN : frequency u ρ ≤ frequency u b := hmono hρ ⟨hab, le_rfl⟩ hρ.2
    have e : ((m : ℝ) / ρ * sphereL2 u ρ + 2 * dirichletEnergy u ρ) / sphereL2 u ρ
        - ((m : ℝ) + 2 * frequency u b) * ρ⁻¹ = 2 / ρ * (frequency u ρ - frequency u b) := by
      have hHρ' := hHρ.ne'
      have hρ' := hρpos.ne'
      have hfr : frequency u ρ = ρ * dirichletEnergy u ρ / sphereL2 u ρ := rfl
      rw [hfr]
      field_simp
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hN)
  have hanti : AntitoneOn φ (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun ρ hρ => (hderiv ρ hρ).continuousAt.continuousWithinAt)
      (fun ρ hρ => (hderiv ρ (interior_subset hρ)).differentiableAt.differentiableWithinAt)
      fun ρ hρ => ?_
    rw [(hderiv ρ (interior_subset hρ)).deriv]
    exact hnonpos ρ (interior_subset hρ)
  have hφ_le : φ b ≤ φ r := hanti hr ⟨hab, le_rfl⟩ hr.2
  have hr0 : 0 < r := ha.trans_le hr.1
  have hHr := hH r hr
  have key : Real.log (sphereL2 u b) + Real.log (r / b) * ((m : ℝ) + 2 * frequency u b)
      ≤ Real.log (sphereL2 u r) := by
    simp only [hφ] at hφ_le
    rw [Real.log_div hr0.ne' hb.ne']
    linarith
  calc sphereL2 u b * (r / b) ^ ((m : ℝ) + 2 * frequency u b)
      = Real.exp (Real.log (sphereL2 u b))
          * Real.exp (Real.log (r / b) * ((m : ℝ) + 2 * frequency u b)) := by
        rw [Real.exp_log hHb, Real.rpow_def_of_pos (div_pos hr0 hb)]
    _ = Real.exp (Real.log (sphereL2 u b) + Real.log (r / b) * ((m : ℝ) + 2 * frequency u b)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (Real.log (sphereL2 u r)) := Real.exp_le_exp.mpr key
    _ = sphereL2 u r := Real.exp_log hHr

/-! ### Positivity of `H` (unique continuation on balls) -/

/-- If `H(r) = 0` then `u ≡ 0` on `B̄(0,r)`: by Cauchy–Schwarz `D(r) = 0`, so `∇u = 0` on the
ball, `u` is constant there, and the constant is `0` because `H(r) = u(0)² σ(∂B) = 0`. -/
theorem eqOn_closedBall_of_sphereL2_eq_zero (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {r : ℝ}
    (hr : 0 < r) (hU' : Metric.closedBall (0 : EN m) r ⊆ U) (hH : sphereL2 u r = 0) :
    ∀ x ∈ Metric.closedBall (0 : EN m) r, u x = 0 := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  -- `D(r) = 0`
  have hD0 : dirichletEnergy u r = 0 := by
    have h := sq_dirichletEnergy_le hm hU hu hharm hr hU'
    rw [hH, zero_mul] at h
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))
  -- `∇u = 0` on the open ball
  have hgrad : ∀ x ∈ Metric.ball (0 : EN m) r, gradient u x = 0 := by
    have hcont : ContinuousOn (fun x => ‖gradient u x‖ ^ 2) (Metric.closedBall (0 : EN m) r) :=
      ((contDiffOn_gradient hU hu).continuousOn.mono hU').norm.pow 2
    have hint : IntegrableOn (fun x => ‖gradient u x‖ ^ 2) (Metric.ball (0 : EN m) r) volume :=
      (hcont.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        Metric.ball_subset_closedBall
    have hae : (fun x => ‖gradient u x‖ ^ 2) =ᵐ[volume.restrict (Metric.ball (0 : EN m) r)] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hint).mp
        hD0
    have heq := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball
      (hcont.mono Metric.ball_subset_closedBall) continuousOn_const
    intro x hx
    have h0 : ‖gradient u x‖ ^ 2 = 0 := heq hx
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0)
  -- `u` is constant on the open ball
  have hconst : ∀ x ∈ Metric.ball (0 : EN m) r, u x = u 0 := by
    intro x hx
    have hdiff : DifferentiableOn ℝ u (Metric.ball (0 : EN m) r) := fun y hy =>
      DifferentiableAt.differentiableWithinAt
        (differentiableAt_of_contDiffOn hU hu1 (hU' (Metric.ball_subset_closedBall hy)))
    refine (convex_ball (0 : EN m) r).is_const_of_fderivWithin_eq_zero hdiff (fun y hy => ?_) hx
      (Metric.mem_ball_self hr)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
    ext w
    rw [← inner_gradient_apply, hgrad y hy, inner_zero_left]
    rfl
  -- and on the closed ball, by continuity
  have hconst' : ∀ x ∈ Metric.closedBall (0 : EN m) r, u x = u 0 := by
    have hcu : ContinuousOn u (Metric.closedBall (0 : EN m) r) := hu1.continuousOn.mono hU'
    exact Set.EqOn.of_subset_closure (f := u) (g := fun _ => u 0) hconst hcu continuousOn_const
      Metric.ball_subset_closedBall (by rw [closure_ball (0 : EN m) hr.ne'])
  -- `H(r) = u(0)² σ(∂B)`, hence `u 0 = 0`
  have hu0 : u 0 = 0 := by
    have hHeq : sphereL2 u r = u 0 ^ 2 * MeanValueND.sphereMeasure (0 : EN m) r := by
      unfold sphereL2 MeanValueND.sphereMeasure
      have hEq : EqOn (fun x => u x ^ 2) (fun _ => u 0 ^ 2) (Metric.sphere (0 : EN m) r) :=
        fun x hx => by
          show u x ^ 2 = u 0 ^ 2
          rw [hconst' x (Metric.sphere_subset_closedBall hx)]
      rw [setIntegral_congr_fun (MeanValueND.measurableSet_sphere' 0 r) hEq, setIntegral_const,
        measureReal_def, smul_eq_mul, mul_comm]
    rw [hHeq] at hH
    rcases mul_eq_zero.mp hH with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    · exact absurd h (MeanValueND.sphereMeasure_pos hm 0 hr).ne'
  intro x hx
  rw [hconst' x hx, hu0]

/-- **Positivity of `H`** (unique continuation on balls via the frequency function): if the
harmonic function `u` is not identically zero on `B(0,R)`, then `H(r) > 0` for every `0 < r < R`. -/
theorem sphereL2_pos (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {R : ℝ}
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) (hne : ∃ x ∈ Metric.ball (0 : EN m) R, u x ≠ 0)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    0 < sphereL2 u r := by
  obtain ⟨x₀, hx₀R, hx₀⟩ := hne
  by_contra hcon
  have hH0 : sphereL2 u r = 0 := le_antisymm (not_lt.mp hcon) (sphereL2_nonneg u r)
  have hsub : ∀ ρ : ℝ, ρ ≤ R → Metric.closedBall (0 : EN m) ρ ⊆ U := fun ρ hρ =>
    (Metric.closedBall_subset_closedBall hρ).trans hU'
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  -- `r < ‖x₀‖ < R`
  have hx₀norm : r < ‖x₀‖ := by
    by_contra h
    exact hx₀ (eqOn_closedBall_of_sphereL2_eq_zero hm hU hu hharm hr (hsub r hrR.le) hH0 x₀
      (mem_closedBall_zero_iff.mpr (not_lt.mp h)))
  have hx₀R' : ‖x₀‖ < R := mem_ball_zero_iff.mp hx₀R
  set R' : ℝ := (‖x₀‖ + R) / 2 with hR'
  have hR'1 : ‖x₀‖ < R' := by rw [hR']; linarith
  have hR'2 : R' < R := by rw [hR']; linarith
  have hR'pos : 0 < R' := by linarith
  -- the radii on whose closed balls `u` vanishes
  set Z : Set ℝ := {ρ | ρ ∈ Icc r R' ∧ ∀ x ∈ Metric.closedBall (0 : EN m) ρ, u x = 0} with hZ
  have hrZ : r ∈ Z :=
    ⟨⟨le_rfl, by linarith⟩, eqOn_closedBall_of_sphereL2_eq_zero hm hU hu hharm hr (hsub r hrR.le) hH0⟩
  have hZne : Z.Nonempty := ⟨r, hrZ⟩
  have hZbdd : BddAbove Z := ⟨R', fun ρ hρ => hρ.1.2⟩
  set r₁ : ℝ := sSup Z with hr₁
  have hr₁ge : r ≤ r₁ := le_csSup hZbdd hrZ
  have hr₁le : r₁ ≤ R' := csSup_le hZne fun ρ hρ => hρ.1.2
  have hr₁pos : 0 < r₁ := hr.trans_le hr₁ge
  -- `u` vanishes on `B̄(0,r₁)`
  have hr₁Z : ∀ x ∈ Metric.closedBall (0 : EN m) r₁, u x = 0 := by
    have hopen : ∀ x ∈ Metric.ball (0 : EN m) r₁, u x = 0 := by
      intro x hx
      obtain ⟨ρ, hρZ, hρ⟩ := exists_lt_of_lt_csSup hZne (mem_ball_zero_iff.mp hx)
      exact hρZ.2 x (mem_closedBall_zero_iff.mpr hρ.le)
    have hcu : ContinuousOn u (Metric.closedBall (0 : EN m) r₁) :=
      hu1.continuousOn.mono (hsub r₁ (hr₁le.trans hR'2.le))
    exact Set.EqOn.of_subset_closure (f := u) (g := fun _ => 0) hopen hcu continuousOn_const
      Metric.ball_subset_closedBall (by rw [closure_ball (0 : EN m) hr₁pos.ne'])
  -- `r₁ < ‖x₀‖ < R'`
  have hr₁x₀ : r₁ < ‖x₀‖ := by
    by_contra h
    exact hx₀ (hr₁Z x₀ (mem_closedBall_zero_iff.mpr (not_lt.mp h)))
  have hr₁R' : r₁ < R' := hr₁x₀.trans hR'1
  -- `H > 0` on `(r₁, R']`
  have hHpos : ∀ ρ : ℝ, r₁ < ρ → ρ ≤ R' → 0 < sphereL2 u ρ := by
    intro ρ hρ1 hρ2
    rcases (sphereL2_nonneg u ρ).lt_or_eq with h | h
    · exact h
    · exfalso
      have hρZ : ρ ∈ Z := ⟨⟨by linarith, hρ2⟩, eqOn_closedBall_of_sphereL2_eq_zero hm hU hu hharm
        (hr₁pos.trans hρ1) (hsub ρ (hρ2.trans hR'2.le)) h.symm⟩
      exact absurd (le_csSup hZbdd hρZ) (not_le.mpr hρ1)
  -- growth bound on `[a, R']`, `r₁ < a < R'`, with the fixed exponent `β = (n−1) + 2N(R')`
  have hgrowth : ∀ a : ℝ, r₁ < a → a < R' →
      sphereL2 u R' * (a / R') ^ ((m : ℝ) + 2 * frequency u R') ≤ sphereL2 u a := by
    intro a ha1 ha2
    exact sphereL2_ge_of_frequency_le hm hU hu hharm hU' (hr₁pos.trans ha1) ha2.le hR'2
      (fun ρ hρ => hHpos ρ (ha1.trans_le hρ.1) hρ.2) a ⟨le_rfl, ha2.le⟩
  -- let `a ↓ r₁`, using the continuity of `H` at `r₁`
  have hHcont : ContinuousAt (sphereL2 u) r₁ :=
    (hasDerivAt_sphereL2 hm hU hu hU' hr₁pos (hr₁le.trans_lt hR'2)).continuousAt
  have hφcont : ContinuousAt (fun a : ℝ => sphereL2 u R' * (a / R') ^ ((m : ℝ) + 2 * frequency u R'))
      r₁ := by
    have h1 : ContinuousAt (fun a : ℝ => a / R') r₁ := continuousAt_id.div_const R'
    have h2 : ContinuousAt (fun x : ℝ => x ^ ((m : ℝ) + 2 * frequency u R')) (r₁ / R') :=
      Real.continuousAt_rpow_const _ _ (Or.inl (div_pos hr₁pos hR'pos).ne')
    exact continuousAt_const.mul
      (ContinuousAt.comp (g := fun x : ℝ => x ^ ((m : ℝ) + 2 * frequency u R'))
        (f := fun a : ℝ => a / R') h2 h1)
  have hlim : sphereL2 u R' * (r₁ / R') ^ ((m : ℝ) + 2 * frequency u R') ≤ sphereL2 u r₁ := by
    have hev : ∀ᶠ a in 𝓝[>] r₁,
        sphereL2 u R' * (a / R') ^ ((m : ℝ) + 2 * frequency u R') ≤ sphereL2 u a := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₁R')]
        with a ha1 ha2
      exact hgrowth a ha1 ha2
    exact le_of_tendsto_of_tendsto (hφcont.tendsto.mono_left nhdsWithin_le_nhds)
      (hHcont.tendsto.mono_left nhdsWithin_le_nhds) hev
  -- but `H(r₁) = 0`
  have hHr₁ : sphereL2 u r₁ = 0 := by
    unfold sphereL2
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [hr₁Z x (Metric.sphere_subset_closedBall hx)]
    ring
  have hpos : 0 < sphereL2 u R' * (r₁ / R') ^ ((m : ℝ) + 2 * frequency u R') :=
    mul_pos (hHpos R' hr₁R' le_rfl) (Real.rpow_pos_of_pos (div_pos hr₁pos hR'pos) _)
  linarith

/-- **Unique continuation on balls**: a harmonic function on `U ⊇ B̄(0,R)` vanishing on some ball
`B(0,r₀)` vanishes on all of `B(0,R)`. -/
theorem eqOn_ball_of_eqOn_ball (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hharm : ∀ x ∈ U, laplacian u x = 0) {R : ℝ}
    (hU' : Metric.closedBall (0 : EN m) R ⊆ U) (hR : 0 < R) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h0 : ∀ x ∈ Metric.ball (0 : EN m) r₀, u x = 0) :
    ∀ x ∈ Metric.ball (0 : EN m) R, u x = 0 := by
  by_contra hcon
  push_neg at hcon
  set ρ : ℝ := min r₀ R / 2 with hρ
  have hρpos : 0 < ρ := by rw [hρ]; exact half_pos (lt_min hr₀ hR)
  have hρR : ρ < R := by
    have := min_le_right r₀ R
    rw [hρ]; linarith
  have hρr₀ : ρ < r₀ := by
    have := min_le_left r₀ R
    rw [hρ]; linarith
  have hpos := sphereL2_pos hm hU hu hharm hU' hcon hρpos hρR
  have hzero : sphereL2 u ρ = 0 := by
    unfold sphereL2
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [h0 x (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hx]; exact hρr₀)]
    ring
  linarith

/-! ### Translation invariance and unique continuation on connected open sets -/

/-- The gradient commutes with translations. -/
theorem gradient_comp_add_right (u : EN m → ℝ) (z x : EN m) :
    gradient (fun y => u (y + z)) x = gradient u (x + z) := by
  rw [gradient, gradient, fderiv_comp_add_right]

/-- The Laplacian commutes with translations. -/
theorem laplacian_comp_add_right (u : EN m → ℝ) (z x : EN m) :
    laplacian (fun y => u (y + z)) x = laplacian u (x + z) := by
  have hg : (fun y => gradient (fun y' => u (y' + z)) y) = fun y => gradient u (y + z) :=
    funext fun y => gradient_comp_add_right u z y
  unfold laplacian div
  rw [hg]
  simp only [fderiv_comp_add_right]

/-- **Unique continuation** for harmonic functions on a connected open set: if `u ≢ 0` on the
preconnected open set `U`, then `u ≢ 0` on every ball `B(z, ε)` with `z ∈ U`. -/
theorem exists_ne_zero_on_ball_of_preconnected (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    (hconn : IsPreconnected U) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hharm : ∀ x ∈ U, laplacian u x = 0) (hne : ∃ x ∈ U, u x ≠ 0) {z : EN m} (hz : z ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Metric.ball z ε, u x ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x₁, hx₁U, hx₁⟩ := hne
  -- the open set of points near which `u` vanishes
  set W : Set (EN m) := {y | ∃ δ > 0, Metric.ball y δ ⊆ U ∧ ∀ x ∈ Metric.ball y δ, u x = 0}
    with hW
  have hWopen : IsOpen W := by
    rw [Metric.isOpen_iff]
    rintro y ⟨δ, hδ, hδU, hδ0⟩
    refine ⟨δ / 2, by positivity, fun y' hy' => ⟨δ / 2, by positivity, ?_, ?_⟩⟩
    · have hsub : Metric.ball y' (δ / 2) ⊆ Metric.ball y δ :=
        Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hy'])
      exact hsub.trans hδU
    · intro x hx
      exact hδ0 x (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hy']) hx)
  have hWne : (U ∩ W).Nonempty := by
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU z hz
    exact ⟨z, hz, min δ ε, lt_min hδ hε, (Metric.ball_subset_ball (min_le_left _ _)).trans hδU,
      fun x hx => hcon x (Metric.ball_subset_ball (min_le_right _ _) hx)⟩
  -- `closure W ∩ U ⊆ W` by unique continuation on balls (centred at a nearby point of `W`)
  have hclos : closure W ∩ U ⊆ W := by
    rintro y ⟨hyW, hyU⟩
    obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨w, hwW, hwy⟩ := Metric.mem_closure_iff.mp hyW (ρ / 4) (by positivity)
    obtain ⟨δ, hδ, -, hδ0⟩ := hwW
    -- translate the centre to `w`
    set v : EN m → ℝ := fun x => u (x + w) with hv
    set U' : Set (EN m) := (fun x => x + w) ⁻¹' U with hU'def
    have hU'open : IsOpen U' := hU.preimage (continuous_id.add continuous_const)
    have hv2 : ContDiffOn ℝ 2 v U' :=
      hu.comp (contDiff_id.add contDiff_const).contDiffOn (fun x hx => hx)
    have hvharm : ∀ x ∈ U', laplacian v x = 0 := fun x hx => by
      rw [hv, laplacian_comp_add_right]
      exact hharm _ hx
    have hball : Metric.closedBall (0 : EN m) (ρ / 2) ⊆ U' := by
      intro x hx
      show x + w ∈ U
      apply hρU
      rw [Metric.mem_ball]
      have hxn : ‖x‖ ≤ ρ / 2 := mem_closedBall_zero_iff.mp hx
      calc dist (x + w) y ≤ dist (x + w) w + dist w y := dist_triangle _ _ _
        _ = ‖x‖ + dist y w := by rw [dist_eq_norm, add_sub_cancel_right, dist_comm]
        _ < ρ := by linarith
    have hv0 : ∀ x ∈ Metric.ball (0 : EN m) δ, v x = 0 := fun x hx =>
      hδ0 (x + w) (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
        exact mem_ball_zero_iff.mp hx)
    have hvball := eqOn_ball_of_eqOn_ball hm hU'open hv2 hvharm hball (by positivity) hδ hv0
    refine ⟨ρ / 4, by positivity, (Metric.ball_subset_ball (by linarith)).trans hρU, ?_⟩
    intro x hx
    have hxw : x - w ∈ Metric.ball (0 : EN m) (ρ / 2) := by
      rw [mem_ball_zero_iff]
      calc ‖x - w‖ = dist x w := (dist_eq_norm x w).symm
        _ ≤ dist x y + dist y w := dist_triangle _ _ _
        _ < ρ / 4 + ρ / 4 := add_lt_add (Metric.mem_ball.mp hx) hwy
        _ = ρ / 2 := by ring
    have h := hvball (x - w) hxw
    rw [hv] at h
    simpa only [sub_add_cancel] using h
  have hsub := hconn.subset_of_closure_inter_subset hWopen hWne hclos
  obtain ⟨δ, hδ, -, hδ0⟩ := hsub hx₁U
  exact hx₁ (hδ0 x₁ (Metric.mem_ball_self hδ))

/-- **Positivity of `H` on a connected domain**: if `u` is harmonic and not identically zero on
the preconnected open set `U ⊇ B̄(0,R)`, then `H(r) > 0` for `0 < r < R`. -/
theorem sphereL2_pos_of_preconnected (hm : 0 < m) {U : Set (EN m)} (hU : IsOpen U)
    (hconn : IsPreconnected U) {u : EN m → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hharm : ∀ x ∈ U, laplacian u x = 0) {R : ℝ} (hU' : Metric.closedBall (0 : EN m) R ⊆ U)
    (hR : 0 < R) (hne : ∃ x ∈ U, u x ≠ 0) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    0 < sphereL2 u r :=
  sphereL2_pos hm hU hu hharm hU'
    (exists_ne_zero_on_ball_of_preconnected hm hU hconn hu hharm hne
      (hU' (Metric.mem_closedBall_self hR.le)) hR) hr hrR

end FrequencyND

end GeneralizedDivergenceStandalone
