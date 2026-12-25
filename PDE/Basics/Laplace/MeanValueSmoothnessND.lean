import PDE.Basics.Laplace.HarmonicEstimatesND
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous functions with the mean value property are smooth and harmonic

On the divergence-theorem model space `EN m = WithLp 2 (EM m × ℝ)` of `ℝ^{m+1}` (`0 < m`) we prove
that a *continuous* function `u` on an open set `Ω` satisfying the mean value property (on spheres,
or on balls) is `C^∞` and harmonic (`laplacian u = 0`, with `laplacian = div ∘ gradient` of
`GeneralizedDivergenceStandalone`).

The proof mollifies with the **radial kernel** `η_ε(y) = f(‖y‖²)`, `f` a one-dimensional
`ContDiffBump`: by polar integration (`MeanValueND.integral_ball_eq_polar`) and the spherical mean
value property, `(η_ε ⋆ u)(x) = u(x) ∫ η_ε` near every point, and the convolution is smooth by
Mathlib's `HasCompactSupport.contDiff_convolution_left`. Harmonicity then follows from
`MeanValueND.laplacian_eq_zero_of_mean_value`.

Main results:

* `MeanValueSmoothND.continuousOn_sphericalMean_of_continuousOn` — continuity in the radius of
  the spherical mean of a continuous function;
* `MeanValueSmoothND.sphere_mean_value_of_ball_mean_value` — the solid mean value property for all
  small radii implies the spherical one (differentiate `∫_{B_r} u = |B_r| u(x)` in `r`);
* `MeanValueSmoothND.radialKernel`, `MeanValueSmoothND.integral_radialKernel_mul_eq` — the radial
  kernel and the identity `∫_{B(x,ε)} η_ε(x − t) u(t) dt = u(x) ∫_{B(x,ε)} η_ε(x − t) dt`;
* `MeanValueSmoothND.contDiffOn_of_sphere_mean_value` — **smoothness**;
* `MeanValueSmoothND.harmonic_of_sphere_mean_value`, `MeanValueSmoothND.harmonic_of_ball_mean_value`
  — continuous functions with the mean value property are `C^∞` and harmonic;
* `MeanValueSmoothND.contDiffOn_of_harmonic` — **interior regularity**: a `C²` harmonic function
  is `C^∞`.
-/

namespace GeneralizedDivergenceStandalone

namespace MeanValueSmoothND

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal Convolution ContDiff

variable {m : ℕ}

/-! ### Continuity of spherical means -/

/-- The spherical mean `ψ(t) = ∫_{S(0,1)} u(x + tω) dσ(ω)` of a function continuous on
`closedBall x R` is continuous on `[-R, R]`. -/
theorem continuousOn_sphericalMean_of_continuousOn (hm : 0 < m) {u : EN m → ℝ} {x : EN m}
    {R : ℝ} (hu : ContinuousOn u (Metric.closedBall x R)) :
    ContinuousOn (MeanValueND.sphericalMean u x) (Icc (-R) R) := by
  haveI := MeanValueND.isFiniteMeasure_restrict_sphere hm (0 : EN m) one_pos
  obtain ⟨C, hC⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn hu
  have hφ : ∀ t : ℝ, Continuous (fun w : EN m => x + t • w) := fun t =>
    continuous_const.add (continuous_id.const_smul t)
  have hmem : ∀ t ∈ Icc (-R) R, ∀ w ∈ Metric.sphere (0 : EN m) 1,
      x + t • w ∈ Metric.closedBall x R :=
    fun t ht w hw => MeanValueND.add_smul_mem_closedBall x hw (abs_le.mpr ht)
  unfold MeanValueND.sphericalMean
  refine continuousOn_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro t ht
    exact (hu.comp (hφ t).continuousOn (fun w hw => hmem t ht w hw)).aestronglyMeasurable
      (MeanValueND.measurableSet_sphere' 0 1)
  · intro t ht
    exact ae_restrict_of_forall_mem (MeanValueND.measurableSet_sphere' 0 1)
      fun w hw => hC _ (hmem t ht w hw)
  · exact ae_restrict_of_forall_mem (MeanValueND.measurableSet_sphere' 0 1) fun w hw =>
      hu.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht => hmem t ht w hw

/-! ### From the solid to the spherical mean value property -/

/-- **Solid ⇒ spherical mean value property**: if `u` is continuous on `closedBall x R` and
`u(x) = ⨍_{B(x,r)} u` for all `0 < r ≤ R`, then `u(x) = ⨍_{∂B(x,r)} u dS` for all `0 < r < R`. -/
theorem sphere_mean_value_of_ball_mean_value (hm : 0 < m) {u : EN m → ℝ} {x : EN m} {R : ℝ}
    (hu : ContinuousOn u (Metric.closedBall x R))
    (hmv : ∀ r : ℝ, 0 < r → r ≤ R →
      u x = (1 / (volume (Metric.ball x r)).toReal) * ∫ y in Metric.ball x r, u y)
    {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    u x = (1 / MeanValueND.sphereMeasure x r) * ∫ y in Metric.sphere x r, u y ∂μHE[m] := by
  set α := (volume (Metric.ball (0 : EN m) 1)).toReal with hα_def
  have hα : 0 < α := HarmonicND.volume_unitBall_pos
  set φ : ℝ → ℝ := fun ρ => ρ ^ m * MeanValueND.sphericalMean u x ρ with hφ_def
  have hψc : ContinuousOn (MeanValueND.sphericalMean u x) (Icc (-R) R) :=
    continuousOn_sphericalMean_of_continuousOn hm hu
  have hφc : ContinuousOn φ (Icc (-R) R) := (continuousOn_id.pow m).mul hψc
  -- `∫_0^s φ = α u(x) s^{m+1}` for `0 < s ≤ R`
  have hG : ∀ s : ℝ, 0 < s → s ≤ R → ∫ ρ in (0 : ℝ)..s, φ ρ = α * u x * s ^ (m + 1) := by
    intro s hs hsR
    have hvol : 0 < (volume (Metric.ball x s)).toReal := HarmonicND.volume_ball_pos x hs
    have h1 := hmv s hs hsR
    rw [one_div, ← div_eq_inv_mul, eq_div_iff hvol.ne'] at h1
    rw [MeanValueND.integral_ball_eq_polar hm x hs
      (hu.mono (Metric.closedBall_subset_closedBall hsR))] at h1
    have h2 : ∫ ρ in Ioo (0 : ℝ) s, ∫ y in Metric.sphere x ρ, u y ∂μHE[m]
        = ∫ ρ in Ioo (0 : ℝ) s, φ ρ :=
      setIntegral_congr_fun measurableSet_Ioo fun ρ hρ =>
        MeanValueND.integral_sphere_eq_sphericalMean u x hρ.1
    rw [intervalIntegral.integral_of_le hs.le, integral_Ioc_eq_integral_Ioo, ← h2, ← h1,
      HarmonicND.volume_ball_toReal x hs]
    ring
  have hderiv1 : HasDerivAt (fun s => ∫ ρ in (0 : ℝ)..s, φ ρ) (φ r) r := by
    have hsub : uIcc (0 : ℝ) r ⊆ Icc (-R) R := by
      rw [uIcc_of_le hr.le]
      exact Icc_subset_Icc (by linarith) hrR.le
    have hsub2 : Ioo (0 : ℝ) R ⊆ Icc (-R) R := fun ρ hρ => ⟨by linarith [hρ.1], hρ.2.le⟩
    refine intervalIntegral.integral_hasDerivAt_right ((hφc.mono hsub).intervalIntegrable) ?_ ?_
    · exact (hφc.mono hsub2).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr, hrR⟩
    · exact hφc.continuousAt (Icc_mem_nhds (by linarith) hrR)
  have hderiv2 : HasDerivAt (fun s => ∫ ρ in (0 : ℝ)..s, φ ρ)
      (α * u x * (((m : ℝ) + 1) * r ^ m)) r := by
    have hpoly : HasDerivAt (fun s : ℝ => α * u x * s ^ (m + 1))
        (α * u x * (((m : ℝ) + 1) * r ^ m)) r := by
      have h := (hasDerivAt_pow (m + 1) r).const_mul (α * u x)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
      exact h
    refine hpoly.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hr hrR] with s hs
    exact hG s hs.1 hs.2.le
  have key : r ^ m * MeanValueND.sphericalMean u x r = α * u x * (((m : ℝ) + 1) * r ^ m) :=
    hderiv1.unique hderiv2
  have hS : ((m : ℝ) + 1) * α = MeanValueND.sphereMeasure (0 : EN m) 1 := by
    have := MeanValueND.volume_ball_eq_sphereMeasure hm (0 : EN m) one_pos
    rwa [one_mul] at this
  have hrm : 0 < r ^ m := pow_pos hr m
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [MeanValueND.integral_sphere_eq_sphericalMean u x hr, MeanValueND.sphereMeasure_eq x hr, ← hS,
    key]
  field_simp

/-! ### The radial kernel -/

/-- The one-dimensional bump with `f = 1` on `[-ε²/2, ε²/2]` and `f = 0` outside `(-ε², ε²)`. -/
noncomputable def radialBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε ^ 2 / 2, ε ^ 2, by positivity, by nlinarith⟩

/-- The **radial kernel** `η_ε(y) = f(‖y‖²)`: smooth, nonnegative, radial, supported in
`closedBall 0 ε`, equal to `1` on `closedBall 0 (ε/2)`. -/
noncomputable def radialKernel (ε : ℝ) (hε : 0 < ε) (y : EN m) : ℝ := radialBump ε hε (‖y‖ ^ 2)

theorem contDiff_radialKernel (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (radialKernel (m := m) ε hε) :=
  (radialBump ε hε).contDiff.comp (contDiff_norm_sq ℝ)

theorem radialKernel_nonneg (ε : ℝ) (hε : 0 < ε) (y : EN m) : 0 ≤ radialKernel ε hε y :=
  (radialBump ε hε).nonneg

theorem radialKernel_eq_zero (ε : ℝ) (hε : 0 < ε) {y : EN m} (hy : ε ≤ ‖y‖) :
    radialKernel ε hε y = 0 := by
  apply (radialBump ε hε).zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  show ε ^ 2 ≤ ‖y‖ ^ 2
  exact pow_le_pow_left₀ hε.le hy 2

theorem radialKernel_eq_one (ε : ℝ) (hε : 0 < ε) {y : EN m} (hy : ‖y‖ ≤ ε / 2) :
    radialKernel ε hε y = 1 := by
  apply (radialBump ε hε).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  show ‖y‖ ^ 2 ≤ ε ^ 2 / 2
  nlinarith [norm_nonneg y]

theorem hasCompactSupport_radialKernel (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (radialKernel (m := m) ε hε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : EN m) ε) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hy (radialKernel_eq_zero ε hε (not_le.mp h).le)

/-- **The mollification identity**: if `u` is continuous on `closedBall x ε` and has the spherical
mean value property at `x` for all radii `0 < ρ < ε`, then
`∫_{B(x,ε)} η_ε(x − t) u(t) dt = u(x) ∫_{B(x,ε)} η_ε(x − t) dt`. -/
theorem integral_radialKernel_mul_eq (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) {u : EN m → ℝ} {x : EN m}
    (hu : ContinuousOn u (Metric.closedBall x ε))
    (hmv : ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      u x = (1 / MeanValueND.sphereMeasure x ρ) * ∫ y in Metric.sphere x ρ, u y ∂μHE[m]) :
    ∫ t in Metric.ball x ε, radialKernel ε hε (x - t) * u t
      = u x * ∫ t in Metric.ball x ε, radialKernel ε hε (x - t) := by
  have hηc : Continuous (fun t : EN m => radialKernel ε hε (x - t)) :=
    (contDiff_radialKernel ε hε).continuous.comp (continuous_const.sub continuous_id)
  rw [MeanValueND.integral_ball_eq_polar hm x hε (f := fun t => radialKernel ε hε (x - t) * u t)
    (hηc.continuousOn.mul hu),
    MeanValueND.integral_ball_eq_polar hm x hε hηc.continuousOn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
  have hσ : 0 < MeanValueND.sphereMeasure x ρ := MeanValueND.sphereMeasure_pos hm x hρ.1
  have hconst : ∀ t ∈ Metric.sphere x ρ,
      radialKernel ε hε (x - t) = radialBump ε hε (ρ ^ 2) := by
    intro t ht
    unfold radialKernel
    rw [← dist_eq_norm, dist_comm, Metric.mem_sphere.mp ht]
  have h1 : ∫ t in Metric.sphere x ρ, radialKernel ε hε (x - t) * u t ∂μHE[m]
      = radialBump ε hε (ρ ^ 2) * ∫ t in Metric.sphere x ρ, u t ∂μHE[m] := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun (MeanValueND.measurableSet_sphere' x ρ) fun t ht => by
      rw [hconst t ht]
  have h2 : ∫ t in Metric.sphere x ρ, radialKernel ε hε (x - t) ∂μHE[m]
      = radialBump ε hε (ρ ^ 2) * MeanValueND.sphereMeasure x ρ := by
    rw [setIntegral_congr_fun (MeanValueND.measurableSet_sphere' x ρ) hconst, setIntegral_const,
      measureReal_def, smul_eq_mul, mul_comm]
    rfl
  have h3 := hmv ρ hρ.1 hρ.2
  rw [one_div, ← div_eq_inv_mul, eq_div_iff hσ.ne'] at h3
  show ∫ t in Metric.sphere x ρ, radialKernel ε hε (x - t) * u t ∂μHE[m]
      = u x * ∫ t in Metric.sphere x ρ, radialKernel ε hε (x - t) ∂μHE[m]
  rw [h1, h2, ← h3]
  ring

/-- The mass `∫_{B(x,ε)} η_ε(x − t) dt` of the radial kernel is positive. -/
theorem integral_radialKernel_pos {ε : ℝ} (hε : 0 < ε) (x : EN m) :
    0 < ∫ t in Metric.ball x ε, radialKernel ε hε (x - t) := by
  have hηc : Continuous (fun t : EN m => radialKernel ε hε (x - t)) :=
    (contDiff_radialKernel ε hε).continuous.comp (continuous_const.sub continuous_id)
  have hδ : 0 < ε / 2 := by positivity
  have h1 : ∫ t in Metric.ball x (ε / 2), radialKernel ε hε (x - t)
      = (volume (Metric.ball x (ε / 2))).toReal := by
    have heq : EqOn (fun t : EN m => radialKernel ε hε (x - t)) (fun _ => (1 : ℝ))
        (Metric.ball x (ε / 2)) := by
      intro t ht
      refine radialKernel_eq_one ε hε ?_
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.mp ht).le
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet heq, setIntegral_const,
      measureReal_def, smul_eq_mul, mul_one]
  have h2 : ∫ t in Metric.ball x (ε / 2), radialKernel ε hε (x - t)
      ≤ ∫ t in Metric.ball x ε, radialKernel ε hε (x - t) :=
    setIntegral_mono_set (HarmonicND.integrableOn_ball_of_continuousOn hηc.continuousOn)
      (ae_of_all _ fun t => radialKernel_nonneg ε hε _)
      (Metric.ball_subset_ball (by linarith)).eventuallyLE
  rw [h1] at h2
  exact lt_of_lt_of_le (HarmonicND.volume_ball_pos x hδ) h2

/-! ### Smoothness and harmonicity -/

/-- **Smoothness**: a continuous function on the open set `Ω` with the spherical mean value property
on every closed ball contained in `Ω` is `C^∞` on `Ω`. -/
theorem contDiffOn_of_sphere_mean_value (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    {u : EN m → ℝ} (hu : ContinuousOn u Ω)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → Metric.closedBall x r ⊆ Ω →
      u x = (1 / MeanValueND.sphereMeasure x r) * ∫ y in Metric.sphere x r, u y ∂μHE[m]) :
    ContDiffOn ℝ ∞ u Ω := by
  refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  set K := Metric.closedBall x₀ (R / 2) with hK_def
  have hKΩ : K ⊆ Ω := (Metric.closedBall_subset_ball (by linarith)).trans hRΩ
  have hε : (0 : ℝ) < R / 8 := by positivity
  set ε := R / 8 with hε_def
  set η : EN m → ℝ := radialKernel ε hε with hη_def
  set ũ : EN m → ℝ := K.indicator u with hũ_def
  have hũ : Integrable ũ volume :=
    ((hu.mono hKΩ).integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      (isCompact_closedBall _ _).measurableSet
  have hconv : ContDiff ℝ ∞ (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ũ) :=
    (hasCompactSupport_radialKernel ε hε).contDiff_convolution_left _
      (contDiff_radialKernel ε hε) hũ.locallyIntegrable
  -- the constant `c = ∫ η_ε > 0`
  set c : ℝ := ∫ t, η t with hc_def
  have hc_eq : ∀ x : EN m, ∫ t in Metric.ball x ε, η (x - t) = c := by
    intro x
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_left_eq_self η volume x]
    intro t ht
    apply radialKernel_eq_zero
    rw [← dist_eq_norm, dist_comm]
    exact not_lt.mp fun h => ht (Metric.mem_ball.mpr h)
  have hc : 0 < c := by
    rw [← hc_eq x₀]
    exact integral_radialKernel_pos hε x₀
  refine ⟨Metric.ball x₀ (R / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), ?_⟩
  have hsmooth : ContDiff ℝ ∞ (fun x => c⁻¹ * (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ũ) x) :=
    contDiff_const.mul hconv
  refine hsmooth.contDiffOn.congr fun x hx => ?_
  have hxK : Metric.closedBall x ε ⊆ K := by
    intro t ht
    have h1 : dist t x ≤ ε := Metric.mem_closedBall.mp ht
    have h2 : dist x x₀ < R / 4 := Metric.mem_ball.mp hx.2
    rw [hK_def, Metric.mem_closedBall]
    calc dist t x₀ ≤ dist t x + dist x x₀ := dist_triangle _ _ _
      _ ≤ R / 2 := by linarith
  have hux : ContinuousOn u (Metric.closedBall x ε) := hu.mono (hxK.trans hKΩ)
  have hmvx : ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      u x = (1 / MeanValueND.sphereMeasure x ρ) * ∫ y in Metric.sphere x ρ, u y ∂μHE[m] :=
    fun ρ hρ hρε => hmv x hx.1 ρ hρ
      ((Metric.closedBall_subset_closedBall hρε.le).trans (hxK.trans hKΩ))
  have hconvx : (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ũ) x = u x * c := by
    rw [convolution_eq_swap]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x ε), ← hc_eq x,
      ← integral_radialKernel_mul_eq hm hε hux hmvx]
    · refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun t ht => ?_
      show η (x - t) * ũ t = η (x - t) * u t
      rw [hũ_def, indicator_of_mem (hxK (Metric.ball_subset_closedBall ht))]
    · intro t ht
      rw [hη_def, radialKernel_eq_zero ε hε ?_, zero_mul]
      rw [← dist_eq_norm, dist_comm]
      exact not_lt.mp fun h => ht (Metric.mem_ball.mpr h)
  show u x = c⁻¹ * (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ũ) x
  rw [hconvx]
  field_simp

/-- **Continuous functions with the spherical mean value property are smooth and harmonic.** -/
theorem harmonic_of_sphere_mean_value (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    {u : EN m → ℝ} (hu : ContinuousOn u Ω)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → Metric.closedBall x r ⊆ Ω →
      u x = (1 / MeanValueND.sphereMeasure x r) * ∫ y in Metric.sphere x r, u y ∂μHE[m]) :
    ContDiffOn ℝ ∞ u Ω ∧ ∀ x ∈ Ω, laplacian u x = 0 := by
  have hsmooth := contDiffOn_of_sphere_mean_value hm hΩ hu hmv
  refine ⟨hsmooth, MeanValueND.laplacian_eq_zero_of_mean_value hm hΩ
    (hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)) fun x hx => ?_⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨ε, hε, fun r hr hrε => hmv x hx r hr ((Metric.closedBall_subset_ball hrε).trans hεΩ)⟩

/-- **Continuous functions with the solid mean value property are smooth and harmonic.** -/
theorem harmonic_of_ball_mean_value (hm : 0 < m) {Ω : Set (EN m)} (hΩ : IsOpen Ω)
    {u : EN m → ℝ} (hu : ContinuousOn u Ω)
    (hmv : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → Metric.closedBall x r ⊆ Ω →
      u x = (1 / (volume (Metric.ball x r)).toReal) * ∫ y in Metric.ball x r, u y) :
    ContDiffOn ℝ ∞ u Ω ∧ ∀ x ∈ Ω, laplacian u x = 0 := by
  have hmvS : ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → Metric.closedBall x r ⊆ Ω →
      u x = (1 / MeanValueND.sphereMeasure x r) * ∫ y in Metric.sphere x r, u y ∂μHE[m] := by
    intro x hx r hr hB
    obtain ⟨R, hrR, hRΩ⟩ := MeanValueND.exists_closedBall_subset hΩ hr.le hB
    exact sphere_mean_value_of_ball_mean_value hm (hu.mono hRΩ)
      (fun s hs hsR => hmv x hx s hs ((Metric.closedBall_subset_closedBall hsR).trans hRΩ)) hr hrR
  exact harmonic_of_sphere_mean_value hm hΩ hu hmvS

/-- **Interior regularity of harmonic functions**: a `C²` function with `Δu = 0` on the open set
`O` is `C^∞` on `O` (mean value property + mollification). -/
theorem contDiffOn_of_harmonic (hm : 0 < m) {O : Set (EN m)} (hO : IsOpen O) {u : EN m → ℝ}
    (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, laplacian u x = 0) : ContDiffOn ℝ ∞ u O :=
  contDiffOn_of_sphere_mean_value hm hO hu.continuousOn fun _ _ _ hr hB =>
    MeanValueND.mean_value_sphere hm hO hB hu hharm hr le_rfl

end MeanValueSmoothND

end GeneralizedDivergenceStandalone
