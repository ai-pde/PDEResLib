import PDE.Basics.Laplace.LaplaceMeanValue
import PDE.Basics.Wave.WaveIVP3D
import PDE.Basics.Wave.WaveGeneralSolution1D

/-!
# Spherical Means for the 3D Wave Equation: the Euler–Poisson–Darboux Layer

For a space-time function `u : ℝ³ → ℝ → ℝ` this file introduces the
time-dependent spherical mean

  `Ū(x₀; r, t) = 1/(4π) ∫_{S²} u(x₀ + r ω, t) dσ(ω)`

and establishes the **Euler–Poisson–Darboux equation**: if `u` solves the
wave equation `u_tt = c² Δu`, then for `r, t > 0`

  `Ū_rr + (2/r) Ū_r = (1/c²) Ū_tt`,

built up from the first form `∂Ū/∂r = 1/(c² 4π r²) ∫_{B(x₀,r)} u_tt dy`, shell
differentiation of the ball integral (FTC in polar coordinates), and
differentiation of `Ū` under the integral sign in `t`.  It concludes with the
`W = r Ū` reduction: `W` solves the **one-dimensional wave equation**
`W_tt = c² W_rr` for `r, t > 0`, with `W(0, t) = 0` and initial data
`W(r, 0) = r·(mean of φ)`, `W_t(r, 0) = r·(mean of ψ)` — the input to
d'Alembert's formula behind Kirchhoff's formula
(Choksi, *PDE: A First Course*, §4.3).

## Main declarations

* `Wave.timeSphericalMean` — the normalized unit-sphere mean at time `t`.
* `Wave.timeSphericalMean_eq_sphere_integral` — for `r > 0` it agrees with the
  `(4πr²)⁻¹`-weighted mean over `sphere x₀ r`.
* `Wave.deriv_timeSphericalMean_r` — the radial derivative as a bulk
  Laplacian integral (flux-to-bulk via the divergence theorem).
* `Wave.epd_first_form` — the EPD identity in first form.
* `Wave.epd_r2_form` — the `r² Ū_r` rearrangement.
* `Wave.deriv_t_timeSphericalMean`, `Wave.deriv2_t_timeSphericalMean` —
  differentiation under the sphere integral in time.
* `Wave.hasDerivAt_ball_integral_r` — shell differentiation
  `∂_R ∫_{B(x₀,R)} f = ∫_{S(x₀,R)} f dσ` for continuous `f` (Choksi (A.11)).
* `Wave.epd_equation` — the full EPD equation
  `Ū_rr + (2/r) Ū_r = (1/c²) Ū_tt`.
* `Wave.sphericalMeanW`, `Wave.epd_W_reduction` — `W = r Ū` solves the 1D wave
  equation `W_tt = c² W_rr`; `Wave.sphericalMeanW_zero`,
  `Wave.sphericalMeanW_initPos`, `Wave.sphericalMeanW_initVel` record the
  boundary and initial data.

## Conventions

Space is `E = EuclideanSpace ℝ (Fin 3)`; space-time functions are curried with
time second; time derivatives are one-variable `deriv`s with the space point
frozen; the spatial Laplacian is Mathlib's `Δ` (bridged to the project
`laplacian` by `Basics.laplacian3d_eq_mathlib`) — matching
`PDE/Basics/Wave/WaveIVP3D.lean`.
-/

noncomputable section

open Real Set MeasureTheory Metric Filter Function InnerProductSpace Laplacian
open scoped BigOperators Topology

namespace Wave

/-- The spherical mean of `u(·, t)` over the sphere of radius `r` about `x₀`,
in normalized unit-sphere form: `Ū(x₀; r, t) = 1/(4π) ∫_{S²} u(x₀ + r ω, t) dσ`. -/
def timeSphericalMean (u : E → ℝ → ℝ) (x₀ : E) (r t : ℝ) : ℝ :=
  1 / (4 * π) * ∫ y in sphere (0 : E) 1, u (x₀ + r • y) t ∂surfaceArea

/-- For `r > 0` the normalized unit-sphere mean agrees with the
`(4πr²)⁻¹`-weighted integral over `sphere x₀ r`. -/
lemma timeSphericalMean_eq_sphere_integral (u : E → ℝ → ℝ) (x₀ : E) (r t : ℝ)
    (hr : 0 < r) :
    timeSphericalMean u x₀ r t =
      1 / (4 * π * r ^ 2) * ∫ x in sphere x₀ r, u x t ∂surfaceArea := by
  unfold timeSphericalMean
  rw [integral_sphere_change_vars x₀ r hr (fun x => u x t), ← mul_assoc]
  congr 1
  have hπ_ne : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **Radial derivative of the time-dependent spherical mean** (flux-to-bulk).
For `u(·, t)` twice continuously differentiable on an open set containing
`closedBall x₀ R` and `0 < r < R`,

  `∂Ū/∂r (x₀; r, t) = 1/(4πr²) ∫_{B(x₀,r)} Δu(y, t) dy`,

where `Δ` is the project Laplacian `_root_.laplacian`.  This is the harmonic
mean-value computation of `laplace_mean_value_property_deriv_zero` with the
bulk term kept instead of vanishing. -/
lemma deriv_timeSphericalMean_r (u : E → ℝ → ℝ) (Ω : Set E) (x₀ : E) (R r t : ℝ)
    (h_open : IsOpen Ω) (h_closed_ball : Metric.closedBall x₀ R ⊆ Ω)
    (h_smooth : ContDiffOn ℝ 2 (fun x => u x t) Ω) (hr : r ∈ Set.Ioo 0 R) :
    deriv (fun s => timeSphericalMean u x₀ s t) r =
      1 / (4 * π * r ^ 2) *
        ∫ x in Metric.ball x₀ r, _root_.laplacian (fun y => u y t) x ∂volume := by
  have h_ev : (fun s => timeSphericalMean u x₀ s t) =ᶠ[𝓝 r]
      (fun s => 1 / (4 * π * s ^ 2) * ∫ x in sphere x₀ s, u x t ∂surfaceArea) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact timeSphericalMean_eq_sphere_integral u x₀ s t hs.1
  calc
    deriv (fun s => timeSphericalMean u x₀ s t) r
      = deriv (fun s => 1 / (4 * π * s ^ 2) * ∫ x in sphere x₀ s, u x t ∂surfaceArea) r :=
        Filter.EventuallyEq.deriv_eq h_ev
    _ = 1 / (4 * π * r ^ 2) *
          ∫ x in sphere x₀ r, (fderiv ℝ (fun y => u y t) x) (x - x₀) * (1 / r) ∂surfaceArea := by
        rw [deriv_spherical_mean (fun y => u y t) Ω x₀ R r h_closed_ball h_open h_smooth hr,
          sphere_integral_revert_vars (fun y => u y t) x₀ r hr.1, ← mul_assoc]
        congr 1; ring
    _ = 1 / (4 * π * r ^ 2) *
          ∫ x in Metric.ball x₀ r, _root_.laplacian (fun y => u y t) x ∂volume := by
        rw [laplace_mean_value_property_bound_eq (fun y => u y t) Ω x₀ r hr.1 h_open
            (Set.Subset.trans (Metric.closedBall_subset_closedBall hr.2.le) h_closed_ball)
            h_smooth,
          divergence_theorem_ball (fun y => u y t) x₀ r hr.1 h_open
            (Set.Subset.trans Metric.closure_ball_subset_closedBall
              (Set.Subset.trans (Metric.closedBall_subset_closedBall hr.2.le) h_closed_ball))
            h_smooth,
          laplace_mean_value_property_vol_eq]

/-- `deriv_timeSphericalMean_r` restated with Mathlib's Laplacian `Δ`
(via the unconditional bridge `Basics.laplacian3d_eq_mathlib`). -/
lemma deriv_timeSphericalMean_r_mathlib (u : E → ℝ → ℝ) (Ω : Set E) (x₀ : E) (R r t : ℝ)
    (h_open : IsOpen Ω) (h_closed_ball : Metric.closedBall x₀ R ⊆ Ω)
    (h_smooth : ContDiffOn ℝ 2 (fun x => u x t) Ω) (hr : r ∈ Set.Ioo 0 R) :
    deriv (fun s => timeSphericalMean u x₀ s t) r =
      1 / (4 * π * r ^ 2) *
        ∫ x in Metric.ball x₀ r, Δ (fun y => u y t) x ∂volume := by
  rw [deriv_timeSphericalMean_r u Ω x₀ R r t h_open h_closed_ball h_smooth hr]
  congr 1
  exact setIntegral_congr_fun measurableSet_ball fun x _ =>
    Basics.laplacian3d_eq_mathlib (fun y => u y t) x

/-!
### Time derivatives: slices of a jointly `C¹` function
-/

/-- For `u` jointly `C¹`, the time slice `u p : ℝ → ℝ` has derivative
`D(uncurry u)(p, τ) (0, 1)` at every `τ`. -/
lemma hasDerivAt_uncurry_slice (u : E → ℝ → ℝ) (p : E) (τ : ℝ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    HasDerivAt (u p) (fderiv ℝ (Function.uncurry u) (p, τ) ((0 : E), (1 : ℝ))) τ := by
  have h1 : HasFDerivAt (Function.uncurry u)
      (fderiv ℝ (Function.uncurry u) (p, τ)) (p, τ) :=
    (hu.differentiable one_ne_zero (p, τ)).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => ((p, s) : E × ℝ)) ((0 : E), (1 : ℝ)) τ :=
    (hasDerivAt_const τ p).prodMk (hasDerivAt_id τ)
  exact h1.comp_hasDerivAt τ h2

/-- **Differentiation of the sphere integral in time** (`HasDerivAt` form).
For `u` jointly `C¹`, the map `τ ↦ ∫_{S²} u(x₀ + r ω, τ) dσ` is differentiable
with derivative `∫_{S²} u_t(x₀ + r ω, t) dσ` (dominated differentiation on the
finite measure `σ|_{S²}`). -/
lemma hasDerivAt_t_sphere_integral (u : E → ℝ → ℝ) (x₀ : E) (r t : ℝ)
    (hu1 : ContDiff ℝ 1 (Function.uncurry u)) :
    HasDerivAt (fun τ => ∫ y in sphere (0 : E) 1, u (x₀ + r • y) τ ∂surfaceArea)
      (∫ y in sphere (0 : E) 1, deriv (u (x₀ + r • y)) t ∂surfaceArea) t := by
  have hu_cont : Continuous (Function.uncurry u) := hu1.continuous
  have h_aff : Continuous fun y : E => x₀ + r • y :=
    continuous_const.add (continuous_id.const_smul r)
  have h_slice_cont : ∀ τ : ℝ, Continuous fun y => u (x₀ + r • y) τ := fun τ =>
    hu_cont.comp (h_aff.prodMk continuous_const)
  have hg : Continuous fun q : E × ℝ =>
      fderiv ℝ (Function.uncurry u) q ((0 : E), (1 : ℝ)) :=
    (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : IsCompact ((Metric.closedBall x₀ |r| ×ˢ Metric.closedBall t 1) : Set (E × ℝ)) :=
    (isCompact_closedBall x₀ |r|).prod (isCompact_closedBall t 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have h_mem : ∀ y ∈ sphere (0 : E) 1, ∀ τ ∈ Metric.ball t 1,
      ((x₀ + r • y, τ) : E × ℝ) ∈ Metric.closedBall x₀ |r| ×ˢ Metric.closedBall t 1 := by
    intro y hy τ hτ
    refine Set.mem_prod.mpr ⟨?_, Metric.mem_closedBall.mpr (Metric.mem_ball.mp hτ).le⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      mem_sphere_zero_iff_norm.mp hy, mul_one, Real.norm_eq_abs]
  have hF'_cont : Continuous fun y => deriv (u (x₀ + r • y)) t := by
    have h_eq : (fun y => deriv (u (x₀ + r • y)) t) =
        fun y => fderiv ℝ (Function.uncurry u) (x₀ + r • y, t) ((0 : E), (1 : ℝ)) :=
      funext fun y => (hasDerivAt_uncurry_slice u (x₀ + r • y) t hu1).deriv
    rw [h_eq]
    exact hg.comp (h_aff.prodMk continuous_const)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) (α := E)
    (μ := surfaceArea.restrict (sphere 0 1))
    (F := fun τ y => u (x₀ + r • y) τ)
    (F' := fun τ y => deriv (u (x₀ + r • y)) τ)
    (x₀ := t)
    (bound := fun _ => C)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun τ => (h_slice_cont τ).aestronglyMeasurable)
    (SphereIntegral.integrableOn_sphere_of_continuous (h_slice_cont t))
    hF'_cont.aestronglyMeasurable
    (by
      rw [MeasureTheory.ae_restrict_iff' isClosed_sphere.measurableSet]
      refine Eventually.of_forall fun y hy τ hτ => ?_
      rw [(hasDerivAt_uncurry_slice u (x₀ + r • y) τ hu1).deriv]
      exact hC _ (h_mem y hy τ hτ))
    (MeasureTheory.integrable_const C)
    (Eventually.of_forall fun y τ _ => by
      rw [(hasDerivAt_uncurry_slice u (x₀ + r • y) τ hu1).deriv]
      exact hasDerivAt_uncurry_slice u (x₀ + r • y) τ hu1)).2

/-- **Time derivative of the time-dependent spherical mean.**  For `u` jointly
`C¹`, `∂Ū/∂t (x₀; r, t) = 1/(4π) ∫_{S²} u_t(x₀ + r ω, t) dσ`. -/
lemma deriv_t_timeSphericalMean (u : E → ℝ → ℝ) (x₀ : E) (r t : ℝ)
    (hu1 : ContDiff ℝ 1 (Function.uncurry u)) :
    deriv (fun τ => timeSphericalMean u x₀ r τ) t =
      1 / (4 * π) * ∫ y in sphere (0 : E) 1, deriv (u (x₀ + r • y)) t ∂surfaceArea := by
  have h := (hasDerivAt_t_sphere_integral u x₀ r t hu1).const_mul (1 / (4 * π))
  exact h.deriv

/-- **Second time derivative of the time-dependent spherical mean.**  For `u`
jointly `C²`, `∂²Ū/∂t² (x₀; r, t) = 1/(4π) ∫_{S²} u_tt(x₀ + r ω, t) dσ`. -/
lemma deriv2_t_timeSphericalMean (u : E → ℝ → ℝ) (x₀ : E) (r t : ℝ)
    (hu2 : ContDiff ℝ 2 (Function.uncurry u)) :
    deriv (deriv (fun τ => timeSphericalMean u x₀ r τ)) t =
      1 / (4 * π) *
        ∫ y in sphere (0 : E) 1, deriv (deriv (u (x₀ + r • y))) t ∂surfaceArea := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu2.of_le one_le_two
  set v : E → ℝ → ℝ := fun p τ => deriv (u p) τ with hv_def
  have hv1 : ContDiff ℝ 1 (Function.uncurry v) := by
    have h_eq : Function.uncurry v =
        fun q : E × ℝ => fderiv ℝ (Function.uncurry u) q ((0 : E), (1 : ℝ)) :=
      funext fun q => (hasDerivAt_uncurry_slice u q.1 q.2 hu1).deriv
    rw [h_eq]
    exact (hu2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have h_first : deriv (fun τ => timeSphericalMean u x₀ r τ) =
      fun τ => timeSphericalMean v x₀ r τ :=
    funext fun τ => by rw [deriv_t_timeSphericalMean u x₀ r τ hu1]; rfl
  rw [h_first, deriv_t_timeSphericalMean v x₀ r t hv1]

/-!
### The Euler–Poisson–Darboux identity, first form
-/

/-- **Euler–Poisson–Darboux identity, first form.**  If `u` is jointly `C²`
and solves the wave equation `u_tt = c² Δu` for positive times, then for
`t > 0` and `r > 0`,

  `∂Ū/∂r (x₀; r, t) = 1/(c² 4π r²) ∫_{B(x₀,r)} u_tt(y, t) dy`. -/
lemma epd_first_form (u : E → ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (x₀ : E) (r t : ℝ)
    (hu2 : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ (x : E) (τ : ℝ), 0 < τ →
      deriv (deriv (u x)) τ = c ^ 2 * Δ (fun y => u y τ) x)
    (ht : 0 < t) (hr : 0 < r) :
    deriv (fun s => timeSphericalMean u x₀ s t) r =
      1 / (c ^ 2 * (4 * π * r ^ 2)) *
        ∫ y in Metric.ball x₀ r, deriv (deriv (u y)) t ∂volume := by
  have h_smooth : ContDiffOn ℝ 2 (fun x => u x t) univ :=
    (hu2.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  rw [deriv_timeSphericalMean_r_mathlib u univ x₀ (r + 1) r t isOpen_univ
    (Set.subset_univ _) h_smooth ⟨hr, lt_add_one r⟩]
  have h_int_eq : ∫ x in Metric.ball x₀ r, Δ (fun y => u y t) x ∂volume =
      ∫ x in Metric.ball x₀ r, (1 / c ^ 2) * deriv (deriv (u x)) t ∂volume :=
    setIntegral_congr_fun measurableSet_ball fun x _ => by
      rw [hwave x t ht, ← mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul]
  rw [h_int_eq, MeasureTheory.integral_const_mul, ← mul_assoc]
  congr 1
  field_simp

/-- **Euler–Poisson–Darboux identity, `r² Ū_r` form**: the rearrangement
`r² ∂Ū/∂r = 1/(c² 4π) ∫_{B(x₀,r)} u_tt dy` feeding the fundamental-theorem-
of-calculus step of the `W = r Ū` reduction. -/
lemma epd_r2_form (u : E → ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (x₀ : E) (r t : ℝ)
    (hu2 : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ (x : E) (τ : ℝ), 0 < τ →
      deriv (deriv (u x)) τ = c ^ 2 * Δ (fun y => u y τ) x)
    (ht : 0 < t) (hr : 0 < r) :
    r ^ 2 * deriv (fun s => timeSphericalMean u x₀ s t) r =
      1 / (c ^ 2 * (4 * π)) *
        ∫ y in Metric.ball x₀ r, deriv (deriv (u y)) t ∂volume := by
  rw [epd_first_form u c hc x₀ r t hu2 hwave ht hr, ← mul_assoc]
  congr 1
  field_simp

/-!
### Shell differentiation of the ball integral
-/

/-- **Shell differentiation of the ball integral** (FTC in polar coordinates,
Choksi (A.11)): for continuous `f : ℝ³ → ℝ` and `R > 0`, the map
`ρ ↦ ∫_{B(x₀,ρ)} f dy` has derivative `∫_{S(x₀,R)} f dσ` at `R`. -/
lemma hasDerivAt_ball_integral_r (f : E → ℝ) (hf : Continuous f) (x₀ : E) (R : ℝ)
    (hR : 0 < R) :
    HasDerivAt (fun ρ => ∫ y in Metric.ball x₀ ρ, f y)
      (∫ y in Metric.sphere x₀ R, f y ∂surfaceArea) R := by
  -- the unit-sphere parametric integral, continuous in the radius
  set h : ℝ → ℝ := fun s => ∫ y in sphere (0 : E) 1, f (x₀ + s • y) ∂surfaceArea with hh_def
  have hh_cont : Continuous h := by
    have h0 : Continuous (Function.uncurry fun (s : ℝ) (y : E) => f (x₀ + s • y)) :=
      hf.comp (continuous_const.add (continuous_fst.smul continuous_snd))
    have h2 := continuous_parametric_integral_of_continuous
      (μ := surfaceArea.restrict (sphere (0 : E) 1)) h0 (isCompact_sphere (0 : E) 1)
    rwa [show (surfaceArea.restrict (sphere (0 : E) 1)).restrict (sphere (0 : E) 1)
        = surfaceArea.restrict (sphere (0 : E) 1) by
      rw [Measure.restrict_restrict isClosed_sphere.measurableSet, Set.inter_self]] at h2
  have hg_cont : Continuous fun s : ℝ => s ^ 2 * h s := (continuous_pow 2).mul hh_cont
  -- FTC-1 for the primitive of the (continuous) shell integrand
  have hG : HasDerivAt (fun ρ => ∫ s in (0:ℝ)..ρ, s ^ 2 * h s) (R ^ 2 * h R) R :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 R)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 R)) hg_cont.continuousAt
  -- near `R`, the ball integral agrees with that primitive (polar decomposition)
  have h_ev : (fun ρ => ∫ y in Metric.ball x₀ ρ, f y) =ᶠ[𝓝 R]
      (fun ρ => ∫ s in (0:ℝ)..ρ, s ^ 2 * h s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hR] with ρ (hρ : 0 < ρ)
    have h_int : IntegrableOn f (Metric.closedBall x₀ ρ) :=
      hf.continuousOn.integrableOn_compact (isCompact_closedBall x₀ ρ)
    have h_ball_closed : ∫ y in Metric.ball x₀ ρ, f y
        = ∫ y in Metric.closedBall x₀ ρ, f y := by
      have h_symm : (Metric.closedBall x₀ ρ : Set E) =ᶠ[ae volume] Metric.ball x₀ ρ := by
        refine MeasureTheory.ae_eq_set.mpr
          ⟨measure_mono_null (fun _ ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2))
            (volume_sphere x₀ ρ), ?_⟩
        rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall]
        exact measure_empty
      rw [MeasureTheory.Measure.restrict_congr_set h_symm]
    rw [h_ball_closed, integral_closedBall_polar f x₀ ρ h_int,
      intervalIntegral.integral_of_le hρ.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
      integral_sphere_change_vars x₀ s hs.1 f
  have h_val : (∫ y in Metric.sphere x₀ R, f y ∂surfaceArea) = R ^ 2 * h R :=
    integral_sphere_change_vars x₀ R hR f
  rw [h_val]
  exact hG.congr_of_eventuallyEq h_ev

/-!
### The full Euler–Poisson–Darboux equation
-/

/-- **The Euler–Poisson–Darboux equation.**  If `u` is jointly `C²` and solves
the wave equation `u_tt = c² Δu` for positive times, then for `t > 0`, `r > 0`
the spherical mean `Ū(r, t) = timeSphericalMean u x₀ r t` satisfies

  `Ū_rr + (2/r) Ū_r = (1/c²) Ū_tt`.

(Equivalently `Ū_tt = c² (Ū_rr + (2/r) Ū_r)`; this orientation keeps the
radial part on the left.)  Route: differentiate the `r² Ū_r` form in `r`
using shell differentiation of the bulk integral
(`hasDerivAt_ball_integral_r`), then identify the resulting sphere integral
of `u_tt` with `Ū_tt` via `deriv2_t_timeSphericalMean`. -/
lemma epd_equation (u : E → ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (x₀ : E) (r t : ℝ)
    (hu2 : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ (x : E) (τ : ℝ), 0 < τ →
      deriv (deriv (u x)) τ = c ^ 2 * Δ (fun y => u y τ) x)
    (ht : 0 < t) (hr : 0 < r) :
    deriv (deriv (fun s => timeSphericalMean u x₀ s t)) r
        + 2 / r * deriv (fun s => timeSphericalMean u x₀ s t) r
      = 1 / c ^ 2 * deriv (deriv (fun τ => timeSphericalMean u x₀ r τ)) t := by
  -- continuity of `u_tt(·, t)` from joint `C²` regularity
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu2.of_le one_le_two
  set v : E → ℝ → ℝ := fun p τ => deriv (u p) τ with hv_def
  have hv1 : ContDiff ℝ 1 (Function.uncurry v) := by
    have h_eq : Function.uncurry v =
        fun q : E × ℝ => fderiv ℝ (Function.uncurry u) q ((0 : E), (1 : ℝ)) :=
      funext fun q => (hasDerivAt_uncurry_slice u q.1 q.2 hu1).deriv
    rw [h_eq]
    exact (hu2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hf_cont : Continuous fun y : E => deriv (deriv (u y)) t := by
    have h_eq : (fun y : E => deriv (deriv (u y)) t) =
        fun y : E => fderiv ℝ (Function.uncurry v) (y, t) ((0 : E), (1 : ℝ)) :=
      funext fun y => (hasDerivAt_uncurry_slice v y t hv1).deriv
    rw [h_eq]
    exact ((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_id.prodMk continuous_const)
  -- the bulk primitive `F` and its shell derivative
  set F : ℝ → ℝ := fun s =>
    1 / (c ^ 2 * (4 * π)) *
      ∫ y in Metric.ball x₀ s, deriv (deriv (u y)) t ∂volume with hF_def
  have hF' : HasDerivAt F
      (1 / (c ^ 2 * (4 * π)) *
        ∫ y in sphere x₀ r, deriv (deriv (u y)) t ∂surfaceArea) r :=
    (hasDerivAt_ball_integral_r _ hf_cont x₀ r hr).const_mul (1 / (c ^ 2 * (4 * π)))
  -- near `r`, `Ū_r(s) = F s / s²` by the `r² Ū_r` form
  have h_ev : deriv (fun s => timeSphericalMean u x₀ s t) =ᶠ[𝓝 r]
      fun s => F s / s ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
    have hFs : F s = s ^ 2 * deriv (fun σ => timeSphericalMean u x₀ σ t) s := by
      simp only [hF_def]
      exact (epd_r2_form u c hc x₀ s t hu2 hwave ht hs).symm
    rw [hFs, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne')]
  -- differentiate the quotient
  have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hUr : HasDerivAt (fun s => F s / s ^ 2)
      ((1 / (c ^ 2 * (4 * π)) *
          (∫ y in sphere x₀ r, deriv (deriv (u y)) t ∂surfaceArea) * r ^ 2
        - F r * (2 * r)) / (r ^ 2) ^ 2) r :=
    hF'.div hd (pow_ne_zero 2 hr.ne')
  have h2 : deriv (deriv (fun s => timeSphericalMean u x₀ s t)) r
      = (1 / (c ^ 2 * (4 * π)) *
          (∫ y in sphere x₀ r, deriv (deriv (u y)) t ∂surfaceArea) * r ^ 2
        - F r * (2 * r)) / (r ^ 2) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq h_ev]
    exact hUr.deriv
  have h1 : deriv (fun s => timeSphericalMean u x₀ s t) r = F r / r ^ 2 :=
    h_ev.eq_of_nhds
  -- identify the sphere integral of `u_tt` with `Ū_tt`
  have h_tt : deriv (deriv (fun τ => timeSphericalMean u x₀ r τ)) t
      = 1 / (4 * π) *
          ∫ y in sphere (0 : E) 1, deriv (deriv (u (x₀ + r • y))) t ∂surfaceArea :=
    deriv2_t_timeSphericalMean u x₀ r t hu2
  have h_change : ∫ y in sphere x₀ r, deriv (deriv (u y)) t ∂surfaceArea
      = r ^ 2 * ∫ y in sphere (0 : E) 1, deriv (deriv (u (x₀ + r • y))) t ∂surfaceArea :=
    integral_sphere_change_vars x₀ r hr (fun y => deriv (deriv (u y)) t)
  -- final algebra: the `F r` terms cancel, the sphere term survives
  rw [h1, h2, h_tt, h_change]
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  ring

/-!
### Radial differentiability of the spherical mean
-/

/-- For `u` jointly `C²` and `s > 0`, the radial slice `σ ↦ Ū(σ, t)` is
differentiable at `s` (from the differentiability of the weighted sphere
integral, `differentiableOn_spherical_mean`). -/
lemma differentiableAt_timeSphericalMean_r (u : E → ℝ → ℝ) (x₀ : E) (s t : ℝ)
    (hu2 : ContDiff ℝ 2 (Function.uncurry u)) (hs : 0 < s) :
    DifferentiableAt ℝ (fun σ => timeSphericalMean u x₀ σ t) s := by
  have h_smooth : ContDiffOn ℝ 2 (fun x => u x t) univ :=
    (hu2.comp (contDiff_id.prodMk contDiff_const)).contDiffOn
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) (s + 1) := ⟨hs, lt_add_one s⟩
  have hAt : DifferentiableAt ℝ
      (fun σ => 1 / (4 * π * σ ^ 2) * ∫ x in sphere x₀ σ, u x t ∂surfaceArea) s :=
    (differentiableOn_spherical_mean (fun x => u x t) univ isOpen_univ x₀ (s + 1)
      (Set.subset_univ _) h_smooth s hs_mem).differentiableAt (isOpen_Ioo.mem_nhds hs_mem)
  refine hAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hs] with σ (hσ : 0 < σ)
  exact timeSphericalMean_eq_sphere_integral u x₀ σ t hσ

/-- Under the hypotheses of `epd_equation`, the radial derivative `Ū_r(·, t)`
is itself differentiable at `r > 0`, with derivative `Ū_rr(r, t)` — i.e. the
second radial derivative of the spherical mean exists.  (From the `r² Ū_r`
form: `Ū_r(s) = F(s)/s²` near `r` with `F` differentiable by shell
differentiation of the ball integral.) -/
lemma hasDerivAt_deriv_timeSphericalMean_r (u : E → ℝ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (x₀ : E) (r t : ℝ)
    (hu2 : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ (x : E) (τ : ℝ), 0 < τ →
      deriv (deriv (u x)) τ = c ^ 2 * Δ (fun y => u y τ) x)
    (ht : 0 < t) (hr : 0 < r) :
    HasDerivAt (deriv (fun s => timeSphericalMean u x₀ s t))
      (deriv (deriv (fun s => timeSphericalMean u x₀ s t)) r) r := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu2.of_le one_le_two
  set v : E → ℝ → ℝ := fun p τ => deriv (u p) τ with hv_def
  have hv1 : ContDiff ℝ 1 (Function.uncurry v) := by
    have h_eq : Function.uncurry v =
        fun q : E × ℝ => fderiv ℝ (Function.uncurry u) q ((0 : E), (1 : ℝ)) :=
      funext fun q => (hasDerivAt_uncurry_slice u q.1 q.2 hu1).deriv
    rw [h_eq]
    exact (hu2.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hf_cont : Continuous fun y : E => deriv (deriv (u y)) t := by
    have h_eq : (fun y : E => deriv (deriv (u y)) t) =
        fun y : E => fderiv ℝ (Function.uncurry v) (y, t) ((0 : E), (1 : ℝ)) :=
      funext fun y => (hasDerivAt_uncurry_slice v y t hv1).deriv
    rw [h_eq]
    exact ((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_id.prodMk continuous_const)
  set F : ℝ → ℝ := fun s =>
    1 / (c ^ 2 * (4 * π)) *
      ∫ y in Metric.ball x₀ s, deriv (deriv (u y)) t ∂volume with hF_def
  have hF' : HasDerivAt F
      (1 / (c ^ 2 * (4 * π)) *
        ∫ y in sphere x₀ r, deriv (deriv (u y)) t ∂surfaceArea) r :=
    (hasDerivAt_ball_integral_r _ hf_cont x₀ r hr).const_mul (1 / (c ^ 2 * (4 * π)))
  have h_ev : deriv (fun s => timeSphericalMean u x₀ s t) =ᶠ[𝓝 r]
      fun s => F s / s ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s (hs : 0 < s)
    have hFs : F s = s ^ 2 * deriv (fun σ => timeSphericalMean u x₀ σ t) s := by
      simp only [hF_def]
      exact (epd_r2_form u c hc x₀ s t hu2 hwave ht hs).symm
    rw [hFs, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne')]
  have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hUr : HasDerivAt (fun s => F s / s ^ 2)
      ((1 / (c ^ 2 * (4 * π)) *
          (∫ y in sphere x₀ r, deriv (deriv (u y)) t ∂surfaceArea) * r ^ 2
        - F r * (2 * r)) / (r ^ 2) ^ 2) r :=
    hF'.div hd (pow_ne_zero 2 hr.ne')
  have h3 := hUr.congr_of_eventuallyEq h_ev
  rw [h3.deriv]
  exact h3

/-!
### The `W = r Ū` reduction to the 1D wave equation
-/

/-- The reduced unknown of the Euler–Poisson–Darboux method:
`W(r, t) = r · Ū(x₀; r, t)`. -/
def sphericalMeanW (u : E → ℝ → ℝ) (x₀ : E) (r t : ℝ) : ℝ :=
  r * timeSphericalMean u x₀ r t

/-- `W(0, t) = 0`: the reduced unknown vanishes on the axis `r = 0`. -/
@[simp] lemma sphericalMeanW_zero (u : E → ℝ → ℝ) (x₀ : E) (t : ℝ) :
    sphericalMeanW u x₀ 0 t = 0 :=
  zero_mul _

/-- **The `W = r Ū` reduction.**  If `u` is jointly `C²` and solves the wave
equation `u_tt = c² Δu` for positive times, then `W(r, t) = r Ū(x₀; r, t)`
satisfies the **one-dimensional wave equation** `W_tt = c² W_rr` for `r > 0`,
`t > 0` (in the two-variable `Wave.xderiv`/`Wave.tderiv` API, with `r` in the
spatial slot).  Algebra: `W_rr = r Ū_rr + 2 Ū_r`, `W_tt = r Ū_tt`, and the EPD
equation gives `r Ū_tt = c² (r Ū_rr + 2 Ū_r)`. -/
lemma epd_W_reduction (u : E → ℝ → ℝ) (c : ℝ) (hc : c ≠ 0) (x₀ : E) (r t : ℝ)
    (hu2 : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ (x : E) (τ : ℝ), 0 < τ →
      deriv (deriv (u x)) τ = c ^ 2 * Δ (fun y => u y τ) x)
    (ht : 0 < t) (hr : 0 < r) :
    tderiv (tderiv (sphericalMeanW u x₀)) r t
      = c ^ 2 * xderiv (xderiv (sphericalMeanW u x₀)) r t := by
  -- time side: `W_tt = r Ū_tt` (the constant `r` passes through both `∂_t`s)
  have hT : tderiv (tderiv (sphericalMeanW u x₀)) r t
      = r * deriv (deriv (fun τ => timeSphericalMean u x₀ r τ)) t := by
    have h1 : (fun τ => deriv (fun σ => sphericalMeanW u x₀ r σ) τ)
        = fun τ => r * deriv (fun σ => timeSphericalMean u x₀ r σ) τ := by
      funext τ
      simp only [sphericalMeanW]
      exact deriv_const_mul_field r
    simp only [tderiv]
    rw [h1, deriv_const_mul_field]
  -- space side: `W_rr = 2 Ū_r + r Ū_rr` (product rule, valid for radii `> 0`)
  have hUr_diff : DifferentiableAt ℝ (fun ρ => timeSphericalMean u x₀ ρ t) r :=
    differentiableAt_timeSphericalMean_r u x₀ r t hu2 hr
  have hUrr := hasDerivAt_deriv_timeSphericalMean_r u c hc x₀ r t hu2 hwave ht hr
  have hx1 : (fun ξ => xderiv (sphericalMeanW u x₀) ξ t) =ᶠ[𝓝 r]
      (fun ξ => timeSphericalMean u x₀ ξ t
        + ξ * deriv (fun ρ => timeSphericalMean u x₀ ρ t) ξ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with ξ (hξ : 0 < ξ)
    have hU : DifferentiableAt ℝ (fun ρ => timeSphericalMean u x₀ ρ t) ξ :=
      differentiableAt_timeSphericalMean_r u x₀ ξ t hu2 hξ
    have hprod : HasDerivAt (fun ρ => ρ * timeSphericalMean u x₀ ρ t)
        (1 * timeSphericalMean u x₀ ξ t
          + ξ * deriv (fun ρ => timeSphericalMean u x₀ ρ t) ξ) ξ :=
      (hasDerivAt_id ξ).mul hU.hasDerivAt
    simp only [xderiv, sphericalMeanW]
    rw [hprod.deriv, one_mul]
  have hx2 : HasDerivAt
      (fun ξ => timeSphericalMean u x₀ ξ t
        + ξ * deriv (fun ρ => timeSphericalMean u x₀ ρ t) ξ)
      (deriv (fun ρ => timeSphericalMean u x₀ ρ t) r
        + (1 * deriv (fun ρ => timeSphericalMean u x₀ ρ t) r
          + r * deriv (deriv (fun ρ => timeSphericalMean u x₀ ρ t)) r)) r :=
    hUr_diff.hasDerivAt.add ((hasDerivAt_id r).mul hUrr)
  have hX : xderiv (xderiv (sphericalMeanW u x₀)) r t
      = deriv (fun ρ => timeSphericalMean u x₀ ρ t) r
        + (1 * deriv (fun ρ => timeSphericalMean u x₀ ρ t) r
          + r * deriv (deriv (fun ρ => timeSphericalMean u x₀ ρ t)) r) := by
    have h0 : xderiv (xderiv (sphericalMeanW u x₀)) r t
        = deriv (fun ξ => xderiv (sphericalMeanW u x₀) ξ t) r := rfl
    rw [h0, Filter.EventuallyEq.deriv_eq hx1]
    exact hx2.deriv
  -- assemble via the EPD equation
  have hepd := epd_equation u c hc x₀ r t hu2 hwave ht hr
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hUtt : deriv (deriv (fun τ => timeSphericalMean u x₀ r τ)) t
      = c ^ 2 * (deriv (deriv (fun s => timeSphericalMean u x₀ s t)) r
        + 2 / r * deriv (fun s => timeSphericalMean u x₀ s t) r) := by
    rw [hepd]
    field_simp
  rw [hT, hX, hUtt]
  field_simp
  ring

/-!
### Initial data of the reduced unknown
-/

/-- At `t = 0` the time-dependent spherical mean of a solution of the 3D wave
IVP is the spherical mean of the initial displacement `φ`. -/
lemma timeSphericalMean_initPos {c : ℝ} {φ ψ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : E) (r : ℝ) :
    timeSphericalMean u x₀ r 0 =
      1 / (4 * π) * ∫ y in sphere (0 : E) 1, φ (x₀ + r • y) ∂surfaceArea := by
  unfold timeSphericalMean
  congr 1
  exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y _ =>
    hu.initPos (x₀ + r • y)

/-- At `t = 0` the time derivative of the spherical mean of a solution of the
3D wave IVP is the spherical mean of the initial velocity `ψ`. -/
lemma timeSphericalMean_initVel {c : ℝ} {φ ψ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : E) (r : ℝ) :
    deriv (fun τ => timeSphericalMean u x₀ r τ) 0 =
      1 / (4 * π) * ∫ y in sphere (0 : E) 1, ψ (x₀ + r • y) ∂surfaceArea := by
  rw [deriv_t_timeSphericalMean u x₀ r 0 (hu.contDiff.of_le one_le_two)]
  congr 1
  exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y _ =>
    hu.initVel (x₀ + r • y)

/-- Initial displacement of the reduced unknown:
`W(r, 0) = r · (spherical mean of φ at radius r)`. -/
lemma sphericalMeanW_initPos {c : ℝ} {φ ψ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : E) (r : ℝ) :
    sphericalMeanW u x₀ r 0 =
      r * (1 / (4 * π) * ∫ y in sphere (0 : E) 1, φ (x₀ + r • y) ∂surfaceArea) := by
  rw [sphericalMeanW, timeSphericalMean_initPos hu x₀ r]

/-- Initial velocity of the reduced unknown:
`W_t(r, 0) = r · (spherical mean of ψ at radius r)`. -/
lemma sphericalMeanW_initVel {c : ℝ} {φ ψ : E → ℝ} {u : E → ℝ → ℝ}
    (hu : IsSolutionWaveIVP3D c φ ψ u) (x₀ : E) (r : ℝ) :
    tderiv (sphericalMeanW u x₀) r 0 =
      r * (1 / (4 * π) * ∫ y in sphere (0 : E) 1, ψ (x₀ + r • y) ∂surfaceArea) := by
  have h1 : (fun τ => sphericalMeanW u x₀ r τ)
      = fun τ => r * timeSphericalMean u x₀ r τ := rfl
  rw [tderiv, h1, deriv_const_mul_field, timeSphericalMean_initVel hu x₀ r]

end Wave
