import PDE.Basics.Wave.WaveKirchhoff3D

/-!
# The spherical-mean solution of the 3D wave equation

For `h ∈ C²(ℝ³)` let `M(x,t) = (1/4π) ∫_{S²} h(x + tω) dσ(ω)` (`Wave.meanData h x t`) and
`u(x,t) = t M(x,t)` (`Wave.sphericalMeanSolution`). Then

* `u(y,t) → 0` and `u_t(y,t) → h(x)` as `(y,t) → (x,0)` (`tendsto_sphericalMeanSolution`,
  `tendsto_deriv_sphericalMeanSolution`);
* `u_tt = Δ_x u` on `ℝ³ × (0,∞)` (`sphericalMeanSolution_waveEq`).

The proof of the wave equation is the Euler–Poisson–Darboux computation for *static* data:
`M_t = (1/(4πt²)) ∫_{B(x,t)} Δh` (flux-to-bulk, `deriv_meanData_eq_ball_integral`), so
`(t² M_t)_t = (1/4π) ∫_{S(x,t)} Δh dσ = t² · (mean of Δh)` (`epd_meanData`), while the Laplacian
in the centre commutes with the sphere integral (`laplacian_sphere_integral_center`,
`laplacian_meanData`). The centre-differentiation engine is
`hasFDerivAt_sphere_integral_center` (dominated differentiation under the unit-sphere integral).
-/

open Real MeasureTheory InnerProductSpace Laplacian Filter Topology Set
open scoped RealInnerProductSpace

namespace Wave

/-- Three-dimensional Euclidean space `ℝ³`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The surface measure of the unit sphere is finite. -/
instance isFiniteMeasure_surfaceArea_restrict_unitSphere :
    IsFiniteMeasure (surfaceArea.restrict (Metric.sphere (0 : E3) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, surfaceArea_sphere_unit]; exact ENNReal.ofReal_lt_top⟩

/-- Continuous functions are integrable on the unit sphere. -/
theorem integrable_unitSphere_of_continuous {G : Type*} [NormedAddCommGroup G] {g : E3 → G}
    (hg : Continuous g) :
    Integrable g (surfaceArea.restrict (Metric.sphere (0 : E3) 1)) := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E3) 1).exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with y hy using hC y hy)

/-- The affine parametrization `y ↦ y + t • ω` is continuous. -/
theorem continuous_add_smul (t : ℝ) (ω : E3) : Continuous fun y : E3 => y + t • ω :=
  continuous_id.add continuous_const

/-! ### Differentiation in the centre under the unit-sphere integral -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Differentiation in the centre under the sphere integral**: for `C¹` `Φ`,
`y ↦ ∫_{S²} Φ(y + tω) dσ` has Fréchet derivative `∫_{S²} DΦ(x + tω) dσ` at `x`. -/
theorem hasFDerivAt_sphere_integral_center {Φ : E3 → G} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) (x : E3) :
    HasFDerivAt (fun y : E3 => ∫ ω in Metric.sphere (0 : E3) 1, Φ (y + t • ω) ∂surfaceArea)
      (∫ ω in Metric.sphere (0 : E3) 1, fderiv ℝ Φ (x + t • ω) ∂surfaceArea) x := by
  have hcont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall x (1 + |t|)).exists_bound_of_continuousOn
    hcont.continuousOn
  have haff : Continuous fun p : E3 × E3 => p.1 + t • p.2 :=
    continuous_fst.add (continuous_snd.const_smul t)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := surfaceArea.restrict (Metric.sphere (0 : E3) 1))
    (F := fun y ω => Φ (y + t • ω)) (F' := fun y ω => fderiv ℝ Φ (y + t • ω))
    (bound := fun _ => C) (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      (hΦ.continuous.comp (continuous_const.add (continuous_id.const_smul t))).aestronglyMeasurable
  · exact integrable_unitSphere_of_continuous
      (hΦ.continuous.comp (continuous_const.add (continuous_id.const_smul t)))
  · exact (hcont.comp (continuous_const.add (continuous_id.const_smul t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem Metric.isClosed_sphere.measurableSet] with ω hω y hy
    apply hC
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hω1 : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
    have hy1 : ‖y - x‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    calc ‖y + t • ω - x‖ = ‖(y - x) + t • ω‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖t • ω‖ := norm_add_le _ _
      _ = ‖y - x‖ + |t| := by rw [norm_smul, hω1, mul_one, Real.norm_eq_abs]
      _ ≤ 1 + |t| := by linarith
  · exact integrable_const C
  · refine Eventually.of_forall fun ω y _ => ?_
    have h1 := (hΦ.differentiable one_ne_zero (y + t • ω)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (t • ω))
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1

/-- The Fréchet derivative of the centre-parametric sphere integral. -/
theorem fderiv_sphere_integral_center {Φ : E3 → G} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) :
    fderiv ℝ (fun y : E3 => ∫ ω in Metric.sphere (0 : E3) 1, Φ (y + t • ω) ∂surfaceArea)
      = fun x => ∫ ω in Metric.sphere (0 : E3) 1, fderiv ℝ Φ (x + t • ω) ∂surfaceArea :=
  funext fun x => (hasFDerivAt_sphere_integral_center hΦ t x).fderiv

/-- The directional derivative of the centre-parametric sphere integral, for scalar `C¹` data. -/
theorem fderiv_sphere_integral_center_apply {Φ : E3 → ℝ} (hΦ : ContDiff ℝ 1 Φ) (t : ℝ) (x v : E3) :
    fderiv ℝ (fun y : E3 => ∫ ω in Metric.sphere (0 : E3) 1, Φ (y + t • ω) ∂surfaceArea) x v
      = ∫ ω in Metric.sphere (0 : E3) 1, fderiv ℝ Φ (x + t • ω) v ∂surfaceArea := by
  rw [(hasFDerivAt_sphere_integral_center hΦ t x).fderiv]
  exact ContinuousLinearMap.integral_apply (integrable_unitSphere_of_continuous
    ((hΦ.continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.const_smul t)))) v

/-- The Laplacian of a `C²` function is continuous. -/
theorem continuous_laplacian_of_contDiff' {Φ : E3 → ℝ} (hΦ : ContDiff ℝ 2 Φ) : Continuous (Δ Φ) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis Φ]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E3) ℝ
    ![stdOrthonormalBasis ℝ E3 i, stdOrthonormalBasis ℝ E3 i]).continuous.comp
    (hΦ.continuous_iteratedFDeriv le_rfl))

/-- Second directional derivatives of the centre-parametric sphere integral of scalar `C²` data:
`D²F(x)[v,v] = ∫_{S²} D²Φ(x + tω)[v,v] dσ`. -/
theorem fderiv_fderiv_sphere_integral_center_apply {Φ : E3 → ℝ} (hΦ : ContDiff ℝ 2 Φ) (t : ℝ)
    (x v : E3) :
    fderiv ℝ (fderiv ℝ (fun y : E3 => ∫ ω in Metric.sphere (0 : E3) 1, Φ (y + t • ω) ∂surfaceArea))
        x v v
      = ∫ ω in Metric.sphere (0 : E3) 1, fderiv ℝ (fderiv ℝ Φ) (x + t • ω) v v ∂surfaceArea := by
  set F : E3 → ℝ := fun y => ∫ ω in Metric.sphere (0 : E3) 1, Φ (y + t • ω) ∂surfaceArea with hF_def
  have hΦ1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (m := 1) (by norm_num)
  have hF1 : fderiv ℝ F = fun y => ∫ ω in Metric.sphere (0 : E3) 1, fderiv ℝ Φ (y + t • ω) ∂surfaceArea :=
    fderiv_sphere_integral_center (hΦ.of_le one_le_two) t
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x := by
    rw [hF1]
    exact (hasFDerivAt_sphere_integral_center hΦ1 t x).differentiableAt
  have hgv : ContDiff ℝ 1 (fun z => fderiv ℝ Φ z v) := hΦ1.clm_apply contDiff_const
  have hFv : (fun y => fderiv ℝ F y v) = fun y =>
      ∫ ω in Metric.sphere (0 : E3) 1, (fun z => fderiv ℝ Φ z v) (y + t • ω) ∂surfaceArea := by
    funext y
    exact fderiv_sphere_integral_center_apply (hΦ.of_le one_le_two) t y v
  have h1 : fderiv ℝ (fderiv ℝ F) x v v = fderiv ℝ (fun y => fderiv ℝ F y v) x v := by
    rw [fderiv_clm_apply hdiff (differentiableAt_const v)]
    simp
  have h2 : ∀ z, fderiv ℝ (fderiv ℝ Φ) z v v = fderiv ℝ (fun y => fderiv ℝ Φ y v) z v := by
    intro z
    rw [fderiv_clm_apply (hΦ1.differentiable one_ne_zero z) (differentiableAt_const v)]
    simp
  rw [h1, hFv, fderiv_sphere_integral_center_apply hgv t x v]
  simp_rw [h2]

/-- **The Laplacian commutes with the centre-parametric sphere integral**: for `C²` `Φ`,
`Δ_x ∫_{S²} Φ(x + tω) dσ = ∫_{S²} (ΔΦ)(x + tω) dσ`. -/
theorem laplacian_sphere_integral_center {Φ : E3 → ℝ} (hΦ : ContDiff ℝ 2 Φ) (t : ℝ) (x : E3) :
    Δ (fun y : E3 => ∫ ω in Metric.sphere (0 : E3) 1, Φ (y + t • ω) ∂surfaceArea) x
      = ∫ ω in Metric.sphere (0 : E3) 1, Δ Φ (x + t • ω) ∂surfaceArea := by
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ Φ)) :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have haff : Continuous fun ω : E3 => x + t • ω := continuous_const.add (continuous_id.const_smul t)
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [fderiv_fderiv_sphere_integral_center_apply hΦ t x]
  refine (integral_finsetSum Finset.univ fun i _ => ?_).symm
  exact integrable_unitSphere_of_continuous
    (((hcont2.comp haff).clm_apply continuous_const).clm_apply continuous_const)

/-! ### Spherical means of static data -/

/-- Joint continuity of the spherical mean `(x, t) ↦ meanData h x t` for continuous `h`. -/
theorem continuous_meanData_uncurry {h : E3 → ℝ} (hh : Continuous h) :
    Continuous fun p : E3 × ℝ => meanData h p.1 p.2 := by
  unfold meanData
  refine continuous_const.mul ?_
  have h0 : Continuous (Function.uncurry fun (p : E3 × ℝ) (ω : E3) => h (p.1 + p.2 • ω)) :=
    hh.comp (continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd))
  have h2 := continuous_parametric_integral_of_continuous
    (μ := surfaceArea.restrict (Metric.sphere (0 : E3) 1)) h0 (isCompact_sphere (0 : E3) 1)
  rwa [show (surfaceArea.restrict (Metric.sphere (0 : E3) 1)).restrict (Metric.sphere (0 : E3) 1)
      = surfaceArea.restrict (Metric.sphere (0 : E3) 1) by
    rw [Measure.restrict_restrict Metric.isClosed_sphere.measurableSet, Set.inter_self]] at h2

/-- Joint continuity of the radial derivative of the spherical mean of `C²` data,
`(x, t) ↦ (1/4π) ∫_{S²} ⟪∇h(x + tω), ω⟫ dσ`. -/
theorem continuous_deriv_meanData_uncurry {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous fun p : E3 × ℝ => deriv (fun s => meanData h p.1 s) p.2 := by
  have heq : (fun p : E3 × ℝ => deriv (fun s => meanData h p.1 s) p.2) = fun p =>
      1 / (4 * π) * ∫ ω in Metric.sphere (0 : E3) 1, ⟪gradient h (p.1 + p.2 • ω), ω⟫ ∂surfaceArea :=
    funext fun p => deriv_meanData hh p.1 p.2
  rw [heq]
  refine continuous_const.mul ?_
  have hgrad : Continuous (gradient h) :=
    (toDual ℝ E3).symm.continuous.comp (hh.continuous_fderiv (by norm_num))
  have h0 : Continuous (Function.uncurry fun (p : E3 × ℝ) (ω : E3) =>
      ⟪gradient h (p.1 + p.2 • ω), ω⟫) :=
    (hgrad.comp (continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd))).inner
      continuous_snd
  have h2 := continuous_parametric_integral_of_continuous
    (μ := surfaceArea.restrict (Metric.sphere (0 : E3) 1)) h0 (isCompact_sphere (0 : E3) 1)
  rwa [show (surfaceArea.restrict (Metric.sphere (0 : E3) 1)).restrict (Metric.sphere (0 : E3) 1)
      = surfaceArea.restrict (Metric.sphere (0 : E3) 1) by
    rw [Measure.restrict_restrict Metric.isClosed_sphere.measurableSet, Set.inter_self]] at h2

/-- The spherical mean of radius `0` is the value at the centre. -/
theorem meanData_zero_radius (h : E3 → ℝ) (x : E3) : meanData h x 0 = h x :=
  timeSphericalMean_zero_radius (fun y _ => h y) x 0

/-- **The Laplacian of the spherical mean is the spherical mean of the Laplacian**:
`Δ_x (meanData h · t) = meanData (Δh) · t` for `C²` `h`. -/
theorem laplacian_meanData {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (t : ℝ) (x : E3) :
    Δ (fun y => meanData h y t) x = meanData (Δ h) x t := by
  have hΦ : ContDiff ℝ 2 (fun y => 1 / (4 * π) * h y) := contDiff_const.mul hh
  have heq : (fun y => meanData h y t) = fun y =>
      ∫ ω in Metric.sphere (0 : E3) 1, (1 / (4 * π) * h (y + t • ω)) ∂surfaceArea := by
    funext y; unfold meanData; rw [integral_const_mul]
  rw [heq, laplacian_sphere_integral_center hΦ t x]
  unfold meanData
  rw [← integral_const_mul]
  refine setIntegral_congr_fun Metric.isClosed_sphere.measurableSet fun ω _ => ?_
  show Δ ((1 / (4 * π)) • h) (x + t • ω) = 1 / (4 * π) * Δ h (x + t • ω)
  rw [laplacian_smul _ hh.contDiffAt, smul_eq_mul]

/-- **Flux-to-bulk**: `∂_t M(x,t) = (1/(4πt²)) ∫_{B(x,t)} Δh` for `t > 0`. -/
theorem deriv_meanData_eq_ball_integral {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (x : E3) {t : ℝ}
    (ht : 0 < t) :
    deriv (fun s => meanData h x s) t = 1 / (4 * π * t ^ 2) * ∫ y in Metric.ball x t, Δ h y := by
  have := deriv_timeSphericalMean_r_mathlib (fun y _ => h y) univ x (t + 1) t 0 isOpen_univ
    (subset_univ _) hh.contDiffOn ⟨ht, by linarith⟩
  exact this

/-- **Euler–Poisson–Darboux for static data**: `M_tt + (2/t) M_t = meanData (Δh) x t` for `t > 0`. -/
theorem epd_meanData {h : E3 → ℝ} (hh : ContDiff ℝ 2 h) (x : E3) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (fun s => meanData h x s)) t + 2 / t * deriv (fun s => meanData h x s) t
      = meanData (Δ h) x t := by
  set M : ℝ → ℝ := fun s => meanData h x s with hM_def
  have hM : ContDiff ℝ 2 M := contDiff_meanData hh x
  have hM'' : HasDerivAt (deriv M) (deriv (deriv M) t) t :=
    ((contDiff_succ_iff_deriv (n := 1) |>.mp hM).2.2.differentiable one_ne_zero t).hasDerivAt
  have hΔ : Continuous (Δ h) := continuous_laplacian_of_contDiff' hh
  have hB : HasDerivAt (fun s => ∫ y in Metric.ball x s, Δ h y)
      (∫ y in Metric.sphere x t, Δ h y ∂surfaceArea) t :=
    hasDerivAt_ball_integral_r (Δ h) hΔ x t ht
  have heq : (fun s => s ^ 2 * deriv M s) =ᶠ[𝓝 t]
      fun s => 1 / (4 * π) * ∫ y in Metric.ball x s, Δ h y := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs0 : (s : ℝ) ≠ 0 := (show (0:ℝ) < s from hs).ne'
    rw [hM_def, deriv_meanData_eq_ball_integral hh x hs]
    field_simp
  have hL : HasDerivAt (fun s => s ^ 2 * deriv M s)
      (2 * t * deriv M t + t ^ 2 * deriv (deriv M) t) t := by
    have h := (hasDerivAt_pow 2 t).mul hM''
    refine h.congr_deriv ?_
    push_cast
    ring
  have hR : HasDerivAt (fun s => 1 / (4 * π) * ∫ y in Metric.ball x s, Δ h y)
      (1 / (4 * π) * ∫ y in Metric.sphere x t, Δ h y ∂surfaceArea) t := hB.const_mul _
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  rw [integral_sphere_change_vars x t ht] at huniq
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have ht0 : t ≠ 0 := ht.ne'
  have key : deriv (deriv M) t + 2 / t * deriv M t
      = (2 * t * deriv M t + t ^ 2 * deriv (deriv M) t) / t ^ 2 := by
    field_simp
    ring
  unfold meanData
  rw [key, huniq]
  field_simp

/-! ### The spherical-mean solution `u = t M` -/

/-- The spherical-mean solution `u(x,t) = t · (1/4π) ∫_{S²} h(x + tω) dσ(ω)`. -/
noncomputable def sphericalMeanSolution (h : E3 → ℝ) (x : E3) (t : ℝ) : ℝ :=
  t * meanData h x t

theorem sphericalMeanSolution_def (h : E3 → ℝ) (x : E3) (t : ℝ) :
    sphericalMeanSolution h x t
      = t * (1 / (4 * π) * ∫ ω in Metric.sphere (0 : E3) 1, h (x + t • ω) ∂surfaceArea) := rfl

variable {h : E3 → ℝ}

/-- `u_t = M + t M_t`. -/
theorem hasDerivAt_sphericalMeanSolution (hh : ContDiff ℝ 2 h) (x : E3) (t : ℝ) :
    HasDerivAt (sphericalMeanSolution h x)
      (meanData h x t + t * deriv (fun s => meanData h x s) t) t := by
  have hM : ContDiff ℝ 2 (fun s => meanData h x s) := contDiff_meanData hh x
  have h := (hasDerivAt_id t).mul (hM.differentiable (by norm_num) t).hasDerivAt
  refine h.congr_deriv ?_
  simp

/-- `u_t = M + t M_t` (`deriv` form). -/
theorem deriv_sphericalMeanSolution (hh : ContDiff ℝ 2 h) (x : E3) :
    deriv (sphericalMeanSolution h x)
      = fun t => meanData h x t + t * deriv (fun s => meanData h x s) t :=
  funext fun t => (hasDerivAt_sphericalMeanSolution hh x t).deriv

/-- **Limit of the displacement**: `u(y,t) → 0` as `(y,t) → (x,0)` with `t > 0`. -/
theorem tendsto_sphericalMeanSolution (hh : ContDiff ℝ 2 h) (x : E3) :
    Tendsto (fun p : E3 × ℝ => sphericalMeanSolution h p.1 p.2)
      (𝓝[{p : E3 × ℝ | 0 < p.2}] (x, 0)) (𝓝 0) := by
  have hc : Continuous fun p : E3 × ℝ => sphericalMeanSolution h p.1 p.2 :=
    continuous_snd.mul (continuous_meanData_uncurry hh.continuous)
  have h0 : sphericalMeanSolution h (x, (0 : ℝ)).1 (x, (0 : ℝ)).2 = 0 := by
    simp [sphericalMeanSolution]
  have := hc.tendsto (x, 0)
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- **Limit of the velocity**: `u_t(y,t) → h(x)` as `(y,t) → (x,0)` with `t > 0`. -/
theorem tendsto_deriv_sphericalMeanSolution (hh : ContDiff ℝ 2 h) (x : E3) :
    Tendsto (fun p : E3 × ℝ => deriv (sphericalMeanSolution h p.1) p.2)
      (𝓝[{p : E3 × ℝ | 0 < p.2}] (x, 0)) (𝓝 (h x)) := by
  have heq : (fun p : E3 × ℝ => deriv (sphericalMeanSolution h p.1) p.2) = fun p =>
      meanData h p.1 p.2 + p.2 * deriv (fun s => meanData h p.1 s) p.2 := by
    funext p; rw [deriv_sphericalMeanSolution hh]
  rw [heq]
  have hc : Continuous fun p : E3 × ℝ =>
      meanData h p.1 p.2 + p.2 * deriv (fun s => meanData h p.1 s) p.2 :=
    (continuous_meanData_uncurry hh.continuous).add
      (continuous_snd.mul (continuous_deriv_meanData_uncurry hh))
  have h0 : meanData h (x, (0 : ℝ)).1 (x, (0 : ℝ)).2
      + (x, (0 : ℝ)).2 * deriv (fun s => meanData h (x, (0 : ℝ)).1 s) (x, (0 : ℝ)).2 = h x := by
    simp [meanData_zero_radius]
  have := hc.tendsto (x, 0)
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `Δ_x u(·,t) = t · meanData (Δh) · t`. -/
theorem laplacian_sphericalMeanSolution (hh : ContDiff ℝ 2 h) (t : ℝ) (x : E3) :
    Δ (fun y => sphericalMeanSolution h y t) x = t * meanData (Δ h) x t := by
  have heq : (fun y => sphericalMeanSolution h y t) = fun y =>
      ∫ ω in Metric.sphere (0 : E3) 1, (t / (4 * π) * h (y + t • ω)) ∂surfaceArea := by
    funext y
    unfold sphericalMeanSolution meanData
    rw [integral_const_mul, ← mul_assoc]
    congr 1
    ring
  rw [heq, laplacian_sphere_integral_center (contDiff_const.mul hh) t x]
  unfold meanData
  have hpt : ∀ ω : E3, Δ (fun y => t / (4 * π) * h y) (x + t • ω)
      = t / (4 * π) * Δ h (x + t • ω) := by
    intro ω
    show Δ ((t / (4 * π)) • h) (x + t • ω) = t / (4 * π) * Δ h (x + t • ω)
    rw [laplacian_smul _ hh.contDiffAt, smul_eq_mul]
  simp_rw [hpt]
  rw [integral_const_mul]
  ring

/-- **The spherical-mean solution solves the wave equation** `u_tt = Δ_x u` on `ℝ³ × (0,∞)`. -/
theorem sphericalMeanSolution_waveEq (hh : ContDiff ℝ 2 h) (x : E3) {t : ℝ} (ht : 0 < t) :
    deriv (deriv (sphericalMeanSolution h x)) t = Δ (fun y => sphericalMeanSolution h y t) x := by
  set M : ℝ → ℝ := fun s => meanData h x s with hM_def
  have hM : ContDiff ℝ 2 M := contDiff_meanData hh x
  have hM' : HasDerivAt M (deriv M t) t := (hM.differentiable (by norm_num) t).hasDerivAt
  have hM'' : HasDerivAt (deriv M) (deriv (deriv M) t) t :=
    ((contDiff_succ_iff_deriv (n := 1) |>.mp hM).2.2.differentiable one_ne_zero t).hasDerivAt
  rw [deriv_sphericalMeanSolution hh x]
  have h2 : HasDerivAt (fun s => M s + s * deriv M s)
      (deriv M t + (1 * deriv M t + t * deriv (deriv M) t)) t :=
    hM'.add ((hasDerivAt_id' t).mul hM'')
  rw [h2.deriv, laplacian_sphericalMeanSolution hh t x]
  have hepd := epd_meanData hh x ht
  have ht0 : t ≠ 0 := ht.ne'
  have : t * meanData (Δ h) x t = t * deriv (deriv M) t + 2 * deriv M t := by
    rw [← hepd]; field_simp; ring
  rw [this]
  ring

end Wave
