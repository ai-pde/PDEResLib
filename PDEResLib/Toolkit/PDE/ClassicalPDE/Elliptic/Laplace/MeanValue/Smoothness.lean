import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MeanValue.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous functions with the mean value property are smooth and harmonic

Let `E` be a finite-dimensional real inner product space of dimension `n` and `σ = μHE[n - 1]` the
surface measure on spheres. A *continuous* function `u` on an open set `Ω` with the mean value
property (on spheres, or on balls) is `C^∞` and harmonic (Mathlib's `Δ u = 0`).

The proof mollifies with the **radial kernel** `η_ε(y) = f(‖y‖²)`, `f` a one-dimensional
`ContDiffBump`: by polar coordinates and the spherical mean value property,
`(η_ε ⋆ u)(x) = u(x) ∫ η_ε` near every point, and the convolution is smooth by Mathlib's
`HasCompactSupport.contDiff_convolution_left`. Harmonicity then follows from
`PDEResLib.Laplace.laplacian_eq_zero_of_mean_value`.

## Main results

* `PDEResLib.Laplace.continuousOn_sphericalMean_of_continuousOn`: continuity in the radius of the
  spherical mean of a continuous function;
* `PDEResLib.Laplace.sphere_mean_value_of_ball_mean_value`: the ball mean value property for all
  small radii implies the spherical one;
* `PDEResLib.Laplace.radialKernel`, `PDEResLib.Laplace.integral_radialKernel_mul_eq`: the radial
  kernel and the identity `∫_{B(x,ε)} η_ε(x − t) u(t) dt = u(x) ∫_{B(x,ε)} η_ε(x − t) dt`;
* `PDEResLib.Laplace.contDiffOn_of_sphere_mean_value`: **smoothness**;
* `PDEResLib.Laplace.harmonic_of_sphere_mean_value`,
  `PDEResLib.Laplace.harmonic_of_ball_mean_value`: continuous functions with the mean value
  property are `C^∞` and harmonic;
* `PDEResLib.Laplace.contDiffOn_of_harmonic`: **interior regularity**, a `C²` harmonic function is
  `C^∞`.
-/

open MeasureTheory Measure Set Filter Metric Module Topology
open scoped ENNReal Convolution ContDiff Laplacian

noncomputable section

namespace PDEResLib.Laplace

/-! ### The radial kernel -/

section RadialKernel

variable {E : Type*} [NormedAddCommGroup E]

/-- The one-dimensional bump with `f = 1` on `[-ε²/2, ε²/2]` and `f = 0` outside `(-ε², ε²)`. -/
def radialBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε ^ 2 / 2, ε ^ 2, by positivity, by nlinarith⟩

/-- The **radial kernel** `η_ε(y) = f(‖y‖²)`: smooth, nonnegative, radial, supported in
`closedBall 0 ε`, equal to `1` on `closedBall 0 (ε/2)`. -/
def radialKernel (ε : ℝ) (hε : 0 < ε) (y : E) : ℝ := radialBump ε hε (‖y‖ ^ 2)

/-- If `0 < ε`, then `radialKernel (E := E) ε hε` is smooth. -/
theorem contDiff_radialKernel [InnerProductSpace ℝ E] (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (radialKernel (E := E) ε hε) :=
  (radialBump ε hε).contDiff.comp (contDiff_norm_sq ℝ)

/-- If `0 < ε`, then `radialKernel ε hε y` is nonnegative. -/
theorem radialKernel_nonneg (ε : ℝ) (hε : 0 < ε) (y : E) :
    0 ≤ radialKernel ε hε y :=
  (radialBump ε hε).nonneg

/-- If `0 < ε` and `ε ≤ ‖y‖`, then `radialKernel ε hε y` vanishes. -/
theorem radialKernel_eq_zero (ε : ℝ) (hε : 0 < ε) {y : E} (hy : ε ≤ ‖y‖) :
    radialKernel ε hε y = 0 := by
  apply (radialBump ε hε).zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ hε.le hy 2

/-- If `0 < ε` and `‖y‖ ≤ ε / 2`, then `radialKernel ε hε y` equals one. -/
theorem radialKernel_eq_one (ε : ℝ) (hε : 0 < ε) {y : E} (hy : ‖y‖ ≤ ε / 2) :
    radialKernel ε hε y = 1 := by
  apply (radialBump ε hε).one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  show ‖y‖ ^ 2 ≤ ε ^ 2 / 2
  nlinarith [norm_nonneg y]

/-- If `0 < ε`, then `radialKernel (E := E) ε hε` has compact support. -/
theorem hasCompactSupport_radialKernel [ProperSpace E] (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (radialKernel (E := E) ε hε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε)
    fun y hy => ?_
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hy (radialKernel_eq_zero ε hε (not_le.mp h).le)

end RadialKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Continuity of spherical means -/

/-- The spherical mean `ψ(t) = ∫_{S(0,1)} u(c + tω) dσ(ω)` of a function continuous on
`closedBall c R` is continuous on `[-R, R]`. -/
theorem continuousOn_sphericalMean_of_continuousOn {u : E → ℝ} {c : E} {R : ℝ}
    (hu : ContinuousOn u (closedBall c R)) : ContinuousOn (sphericalMean u c) (Icc (-R) R) := by
  haveI := isFiniteMeasure_restrict_sphere (0 : E) one_pos
  have hS : MeasurableSet (sphere (0 : E) 1) := isClosed_sphere.measurableSet
  obtain ⟨C, hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hu
  have hmem : ∀ t ∈ Icc (-R) R, ∀ w ∈ sphere (0 : E) 1, c + t • w ∈ closedBall c R :=
    fun t ht w hw => add_smul_mem_closedBall c hw (abs_le.mpr ht)
  refine continuousOn_of_dominated (bound := fun _ => C) (fun t ht => ?_) (fun t ht => ?_)
    (integrable_const C) ?_
  · exact (hu.comp (by fun_prop : Continuous fun w : E => c + t • w).continuousOn
      fun w hw => hmem t ht w hw).aestronglyMeasurable hS
  · exact ae_restrict_of_forall_mem hS fun w hw => hC _ (hmem t ht w hw)
  · exact ae_restrict_of_forall_mem hS fun w hw =>
      hu.comp (by fun_prop : Continuous fun t : ℝ => c + t • w).continuousOn
        fun t ht => hmem t ht w hw

/-! ### From the ball to the sphere mean value property -/

/-- **Ball ⇒ sphere mean value property**: if `u` is continuous on `closedBall c R` and
`u c = ⨍_{B(c,r)} u` for all `0 < r ≤ R`, then `u c = ⨍_{S(c,r)} u dσ` for all `0 < r < R`. -/
theorem sphere_mean_value_of_ball_mean_value [Nontrivial E] {u : E → ℝ} {c : E} {R : ℝ}
    (hu : ContinuousOn u (closedBall c R))
    (hmv : ∀ r : ℝ, 0 < r → r ≤ R → u c = ⨍ y in ball c r, u y) {r : ℝ} (hr : 0 < r)
    (hrR : r < R) : u c = ⨍ y in sphere c r, u y ∂μHE[finrank ℝ E - 1] := by
  set n := finrank ℝ E with hn_def
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel finrank_pos
  set α := (volume : Measure E).real (ball 0 1) with hα_def
  set φ : ℝ → ℝ := fun ρ => ρ ^ (n - 1) * sphericalMean u c ρ with hφ_def
  have hφc : ContinuousOn φ (Icc (-R) R) :=
    (continuousOn_id.pow _).mul (continuousOn_sphericalMean_of_continuousOn hu)
  -- `∫_0^s φ = α u(c) sⁿ` for `0 < s ≤ R`
  have hG : ∀ s : ℝ, 0 < s → s ≤ R → ∫ ρ in (0 : ℝ)..s, φ ρ = α * u c * s ^ n := by
    intro s hs hsR
    have hus : ContinuousOn u (closedBall c s) := hu.mono (closedBall_subset_closedBall hsR)
    have h1 := measure_smul_setAverage (μ := volume) u (s := ball c s) measure_ball_lt_top.ne
    rw [← hmv s hs hsR, setIntegral_ball_eq_integral_Ioo_integral_sphere c
      ((hus.integrableOn_compact (isCompact_closedBall c s)).mono_set ball_subset_closedBall),
      smul_eq_mul, measureReal_def, addHaar_ball_of_pos _ _ hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at h1
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo,
      ← setIntegral_congr_fun measurableSet_Ioo fun ρ hρ =>
        setIntegral_sphere_eq_sphericalMean u c hρ.1, ← h1]
    ring
  have hderiv1 : HasDerivAt (fun s => ∫ ρ in (0 : ℝ)..s, φ ρ) (φ r) r := by
    have hsub : uIcc (0 : ℝ) r ⊆ Icc (-R) R := by
      rw [uIcc_of_le hr.le]
      exact Icc_subset_Icc (by linarith) hrR.le
    refine intervalIntegral.integral_hasDerivAt_right (hφc.mono hsub).intervalIntegrable ?_
      (hφc.continuousAt (Icc_mem_nhds (by linarith) hrR))
    have hsub' : Ioo (0 : ℝ) R ⊆ Icc (-R) R := fun _ hρ => ⟨by linarith [hρ.1], hρ.2.le⟩
    exact (hφc.mono hsub').stronglyMeasurableAtFilter
      isOpen_Ioo r ⟨hr, hrR⟩
  have hderiv2 : HasDerivAt (fun s => ∫ ρ in (0 : ℝ)..s, φ ρ) (α * u c * (n * r ^ (n - 1))) r :=
    ((hasDerivAt_pow n r).const_mul (α * u c)).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hr hrR] with s hs using hG s hs.1 hs.2.le)
  have key : r ^ (n - 1) * sphericalMean u c r = α * u c * (n * r ^ (n - 1)) :=
    hderiv1.unique hderiv2
  have hS : (n : ℝ) * α = (μHE[n - 1] : Measure E).real (sphere 0 1) := by
    simpa using finrank_mul_measureReal_ball (0 : E) one_pos
  have hrn : r ^ (n - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  have hψ : sphericalMean u c r = n * α * u c := by
    apply mul_left_cancel₀ hrn
    rw [key]
    ring
  rw [setAverage_sphere_eq_sphericalMean u c hr, hψ, ← hS,
    inv_mul_cancel_left₀ (hS ▸ measureReal_sphere_pos (0 : E) one_pos).ne']

/-- **The mollification identity**: if `u` is continuous on `closedBall x ε` and has the spherical
mean value property at `x` for all radii `0 < ρ < ε`, then
`∫_{B(x,ε)} η_ε(x − t) u(t) dt = u(x) ∫_{B(x,ε)} η_ε(x − t) dt`. -/
theorem integral_radialKernel_mul_eq [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {u : E → ℝ} {x : E}
    (hu : ContinuousOn u (closedBall x ε))
    (hmv : ∀ ρ : ℝ, 0 < ρ → ρ < ε → u x = ⨍ y in sphere x ρ, u y ∂μHE[finrank ℝ E - 1]) :
    ∫ t in ball x ε, radialKernel ε hε (x - t) * u t =
      u x * ∫ t in ball x ε, radialKernel ε hε (x - t) := by
  have hηc : Continuous (fun t : E => radialKernel ε hε (x - t)) :=
    (contDiff_radialKernel ε hε).continuous.comp (continuous_const.sub continuous_id)
  have hint : ∀ {f : E → ℝ}, ContinuousOn f (closedBall x ε) → IntegrableOn f (ball x ε) :=
    fun hf => (hf.integrableOn_compact (isCompact_closedBall x ε)).mono_set ball_subset_closedBall
  rw [setIntegral_ball_eq_integral_Ioo_integral_sphere x
      (f := fun t => radialKernel ε hε (x - t) * u t) (hint (hηc.continuousOn.mul hu)),
    setIntegral_ball_eq_integral_Ioo_integral_sphere x (hint hηc.continuousOn),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  have hS : MeasurableSet (sphere x ρ) := isClosed_sphere.measurableSet
  have hconst : ∀ t ∈ sphere x ρ, radialKernel ε hε (x - t) = radialBump ε hε (ρ ^ 2) :=
    fun t ht => by rw [radialKernel, ← dist_eq_norm, dist_comm, mem_sphere.mp ht]
  rw [setIntegral_congr_fun hS fun t ht => by rw [hconst t ht], integral_const_mul,
    setIntegral_congr_fun hS hconst, setIntegral_const, smul_eq_mul,
    ← measure_smul_setAverage _ (euclideanHausdorffMeasure_sphere_lt_top x hρ.1).ne,
    ← hmv ρ hρ.1 hρ.2, smul_eq_mul]
  ring

/-- The mass `∫_{B(x,ε)} η_ε(x − t) dt` of the radial kernel is positive. -/
theorem integral_radialKernel_pos {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 < ∫ t in ball x ε, radialKernel ε hε (x - t) := by
  have hηc : Continuous (fun t : E => radialKernel ε hε (x - t)) :=
    (contDiff_radialKernel ε hε).continuous.comp (continuous_const.sub continuous_id)
  have h1 : ∫ t in ball x (ε / 2), radialKernel ε hε (x - t) =
      (volume : Measure E).real (ball x (ε / 2)) := by
    rw [setIntegral_congr_fun isOpen_ball.measurableSet fun t ht => radialKernel_eq_one ε hε
      (by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp ht).le), setIntegral_const,
      smul_eq_mul, mul_one]
  have h2 : ∫ t in ball x (ε / 2), radialKernel ε hε (x - t) ≤
      ∫ t in ball x ε, radialKernel ε hε (x - t) :=
    setIntegral_mono_set ((hηc.continuousOn.integrableOn_compact (isCompact_closedBall x ε)
      ).mono_set ball_subset_closedBall) (ae_of_all _ fun t => radialKernel_nonneg ε hε _)
      (Filter.Eventually.of_forall (ball_subset_ball (by linarith)))
  rw [h1] at h2
  exact lt_of_lt_of_le (ENNReal.toReal_pos (measure_ball_pos volume x (by positivity)).ne'
    measure_ball_lt_top.ne) h2

/-! ### Smoothness and harmonicity -/

/-- **Smoothness**: a continuous function on the open set `Ω` with the spherical mean value property
on every closed ball contained in `Ω` is `C^∞` on `Ω`. -/
theorem contDiffOn_of_sphere_mean_value [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContinuousOn u Ω)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω →
      u x = ⨍ y in sphere x r, u y ∂μHE[finrank ℝ E - 1]) :
    ContDiffOn ℝ ∞ u Ω := by
  refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  set K := closedBall x₀ (R / 2) with hK_def
  have hKΩ : K ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hRΩ
  have hε : (0 : ℝ) < R / 8 := by positivity
  set ε := R / 8 with hε_def
  set η : E → ℝ := radialKernel ε hε with hη_def
  set ũ : E → ℝ := K.indicator u with hũ_def
  have hũ : Integrable ũ volume :=
    ((hu.mono hKΩ).integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      (isCompact_closedBall _ _).measurableSet
  have hconv : ContDiff ℝ ∞ (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ũ) :=
    (hasCompactSupport_radialKernel ε hε).contDiff_convolution_left _
      (contDiff_radialKernel ε hε) hũ.locallyIntegrable
  -- the constant `c = ∫ η_ε > 0`
  set c : ℝ := ∫ t, η t with hc_def
  have hc_eq : ∀ x : E, ∫ t in ball x ε, η (x - t) = c := by
    intro x
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_left_eq_self η volume x]
    intro t ht
    apply radialKernel_eq_zero
    rw [← dist_eq_norm, dist_comm]
    exact not_lt.mp fun h => ht (mem_ball.mpr h)
  have hc : 0 < c := hc_eq x₀ ▸ integral_radialKernel_pos hε x₀
  refine ⟨ball x₀ (R / 4), isOpen_ball, mem_ball_self (by positivity), ?_⟩
  have hsmooth : ContDiff ℝ ∞ (fun x => c⁻¹ * (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ũ) x) :=
    contDiff_const.mul hconv
  refine hsmooth.contDiffOn.congr fun x hx => ?_
  have hxK : closedBall x ε ⊆ K := by
    intro t ht
    have h1 : dist t x ≤ ε := mem_closedBall.mp ht
    have h2 : dist x x₀ < R / 4 := mem_ball.mp hx.2
    rw [hK_def, mem_closedBall]
    linarith [dist_triangle t x x₀]
  have hconvx : (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ũ) x = u x * c := by
    rw [convolution_eq_swap]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball x ε), ← hc_eq x,
      ← integral_radialKernel_mul_eq hε (hu.mono (hxK.trans hKΩ)) fun ρ hρ hρε =>
        hmv x hx.1 ρ hρ ((closedBall_subset_closedBall hρε.le).trans (hxK.trans hKΩ))]
    · refine setIntegral_congr_fun isOpen_ball.measurableSet fun t ht => ?_
      show η (x - t) * ũ t = η (x - t) * u t
      rw [hũ_def, indicator_of_mem (hxK (ball_subset_closedBall ht))]
    · intro t ht
      rw [hη_def, radialKernel_eq_zero ε hε ?_, zero_mul]
      rw [← dist_eq_norm, dist_comm]
      exact not_lt.mp fun h => ht (mem_ball.mpr h)
  show u x = c⁻¹ * (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ũ) x
  rw [hconvx, mul_comm, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]

/-- **Continuous functions with the spherical mean value property are smooth and harmonic.** -/
theorem harmonic_of_sphere_mean_value [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContinuousOn u Ω)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω →
      u x = ⨍ y in sphere x r, u y ∂μHE[finrank ℝ E - 1]) :
    ContDiffOn ℝ ∞ u Ω ∧ ∀ x ∈ Ω, Δ u x = 0 := by
  have hsmooth := contDiffOn_of_sphere_mean_value hΩ hu hmv
  refine ⟨hsmooth, laplacian_eq_zero_of_mean_value hΩ
    (hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)) fun x hx => ?_⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨ε, hε, fun r hr hrε => hmv x hx r hr ((closedBall_subset_ball hrε).trans hεΩ)⟩

/-- **Continuous functions with the ball mean value property are smooth and harmonic.** -/
theorem harmonic_of_ball_mean_value [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContinuousOn u Ω)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → closedBall x r ⊆ Ω → u x = ⨍ y in ball x r, u y) :
    ContDiffOn ℝ ∞ u Ω ∧ ∀ x ∈ Ω, Δ u x = 0 := by
  refine harmonic_of_sphere_mean_value hΩ hu fun x hx r hr hB => ?_
  obtain ⟨R, hrR, hRΩ⟩ := exists_closedBall_subset hΩ hr.le hB
  exact sphere_mean_value_of_ball_mean_value (hu.mono hRΩ)
    (fun s hs hsR => hmv x hx s hs ((closedBall_subset_closedBall hsR).trans hRΩ)) hr hrR

/-- **Interior regularity of harmonic functions**: a `C²` function with `Δu = 0` on the open set
`O` is `C^∞` on `O`. -/
theorem contDiffOn_of_harmonic {O : Set E} (hO : IsOpen O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) : ContDiffOn ℝ ∞ u O := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [show u = fun _ => u 0 from funext fun x => by rw [Subsingleton.elim x 0]]
    exact contDiffOn_const
  exact contDiffOn_of_sphere_mean_value hO hu.continuousOn fun _ _ _ hr hB =>
    mean_value_sphere hO hB hu hharm hr

end PDEResLib.Laplace
