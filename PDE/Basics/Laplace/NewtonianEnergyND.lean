import PDE.Basics.Laplace.RepresentationFormulaND
import PDE.Basics.Wave.WaveFinitePropagationEuclidean
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The Coulomb energy of the Newtonian potential in `ℝ³`

On `EN 2 = ℝ³` (divergence-theorem model space), with `Φ(z) = 1/(4π‖z‖)` the fundamental solution
of `−Δ` (`Laplace.RepresentationND.Phi 2`; `Phi_two_eq` evaluates the library constant
`σ₃ = |∂B₁| = 4π`, `sphereMeasure_EN2`), the **Newtonian potential**
`u(x) = ∫ Φ(x − y) f(y) dy` of `f ∈ C²_c(ℝ³)` (`potential`) satisfies:

* `contDiff_potential` — `u ∈ C^n` whenever `f ∈ C^n_c` (`u = Φ ∗ f` is a convolution with a locally
  integrable kernel);
* `neg_laplacian_potential` — `−Δu = f` (Poisson's equation);
* `abs_potential_le`, `norm_gradient_potential_le` — the decay `|u(x)| ≤ C/‖x‖`,
  `‖∇u(x)‖ ≤ C'/‖x‖²` for `‖x‖ ≥ 2R` when `supp f ⊆ B(0,R)` (the gradient formula
  `⟪∇u(x), w⟫ = −∫_{B_R} f ∂_w Φ(· − x)` is obtained by integrating by parts the convolution
  formula `∇u = Φ ∗ ∇f` on the ball `B(0,R)`, `inner_gradient_potential_eq`);
* `integral_norm_gradient_sq_eq` — the **energy identity** `∫_{ℝ³} |∇u|² = ∫_{ℝ³} f u`, hence
  (`integral_norm_gradient_sq_eq_coulomb`) `∫ |∇u|² = (1/4π) ∬ f(x) f(y)/|x − y| dx dy`
  (the **Coulomb energy** of `f`): Green's first identity on `B(0,R)` and `R → ∞`, the boundary
  term being `O(1/R)` by the decay estimates.

`laplacian = div ∘ gradient` is the Laplacian of `GeneralizedDivergenceStandalone` (equal to
Mathlib's `Δ`).
-/

namespace Laplace.NewtonianEnergyND

open MeasureTheory Set Filter Topology GeneralizedDivergenceStandalone
  GeneralizedDivergenceStandalone.MeanValueND Laplace.RepresentationND Real
open scoped RealInnerProductSpace Convolution ContDiff

/-! ### The constant `σ₃ = 4π` -/

/-- `|B(0,1)| = 4π/3` in `EN 2 = ℝ³` (transport along the linear isometry `euclidToEN`). -/
theorem volume_unitBall_EN2 : (volume (Metric.ball (0 : EN 2) 1)).toReal = 4 * π / 3 := by
  set A := Wave.FiniteSpeedND.euclidToEN 2 with hA
  have hmp : MeasurePreserving A volume volume := A.measurePreserving
  have hpre : A ⁻¹' Metric.ball (0 : EN 2) 1 = Metric.ball 0 1 := by
    have h := A.isometry.preimage_ball 0 1
    rwa [map_zero] at h
  have h1 : volume (Metric.ball (0 : EN 2) 1)
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [← hmp.measure_preimage measurableSet_ball.nullMeasurableSet, hpre]
  rw [h1, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **The area of the unit sphere in `ℝ³` is `4π`.** -/
theorem sphereMeasure_EN2 : sphereMeasure (0 : EN 2) 1 = 4 * π := by
  have h := volume_ball_eq_sphereMeasure (m := 2) (by norm_num) (0 : EN 2) one_pos
  rw [volume_unitBall_EN2] at h
  push_cast at h
  linarith

/-- The fundamental solution of `−Δ` in `ℝ³`: `Φ(z) = 1/(4π‖z‖)`. -/
theorem Phi_two_eq (z : EN 2) : Phi 2 z = 1 / (4 * π * ‖z‖) := by
  rw [Phi_def, sphereMeasure_EN2]
  norm_num

/-! ### The Newtonian potential -/

/-- The Newtonian potential `u(x) = ∫ Φ(x − y) f(y) dy = (1/4π) ∫ f(y)/‖x − y‖ dy`. -/
noncomputable def potential (f : EN 2 → ℝ) (x : EN 2) : ℝ := ∫ y, Phi 2 (x - y) * f y

theorem potential_apply (f : EN 2 → ℝ) (x : EN 2) :
    potential f x = ∫ y, (1 / (4 * π * ‖x - y‖)) * f y := by
  simp only [potential, Phi_two_eq]

/-- `u(x) = ∫ Φ(z) f(x − z) dz`. -/
theorem potential_eq_conv (f : EN 2 → ℝ) :
    potential f = fun x => ∫ z, Phi 2 z • f (x - z) := by
  funext x
  unfold potential
  rw [← integral_sub_left_eq_self (fun z => Phi 2 z • f (x - z)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [sub_sub_cancel, smul_eq_mul]

/-- `u = Φ ∗ f`. -/
theorem potential_eq_convolution (f : EN 2 → ℝ) :
    potential f = Phi 2 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  rw [potential_eq_conv]
  funext x
  rw [convolution_lsmul]

theorem locallyIntegrable_Phi : LocallyIntegrable (Phi 2) (volume : Measure (EN 2)) := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, -, hkR⟩ := hk.isBounded.subset_ball_lt 0 0
  exact (integrableOn_Phi_ball le_rfl R).mono_set hkR

/-- **Regularity**: `u ∈ C^n` for `f ∈ C^n_c`. -/
theorem contDiff_potential {f : EN 2 → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (hfs : HasCompactSupport f) : ContDiff ℝ n (potential f) := by
  rw [potential_eq_convolution]
  exact hfs.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) locallyIntegrable_Phi hf

/-- **Poisson's equation** `−Δu = f`. -/
theorem neg_laplacian_potential {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (x : EN 2) : -laplacian (potential f) x = f x :=
  neg_laplacian_newtonianPotential le_rfl hf hfs x

/-- `∇u(x) = ∫ Φ(z) ∇f(x − z) dz`. -/
theorem gradient_potential {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    (x : EN 2) : gradient (potential f) x = ∫ z, Phi 2 z • gradient f (x - z) := by
  rw [potential_eq_conv]
  exact gradient_integral_Phi_smul_sub le_rfl hf hfs x

/-! ### Decay -/

/-- Points of the support of `f` have norm `< R`. -/
theorem norm_lt_of_ne_zero {f : EN 2 → ℝ} {R : ℝ} (hsupp : tsupport f ⊆ Metric.ball 0 R) {y : EN 2}
    (hy : f y ≠ 0) : ‖y‖ < R := by
  have := hsupp (subset_tsupport _ hy)
  rwa [mem_ball_zero_iff] at this

/-- **Decay of the potential**: `|u(x)| ≤ (2 ∫|f|)/(4π ‖x‖)` for `‖x‖ ≥ 2R`, `supp f ⊆ B(0,R)`. -/
theorem abs_potential_le {f : EN 2 → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) {R : ℝ}
    (hR : 0 < R) (hsupp : tsupport f ⊆ Metric.ball 0 R) {x : EN 2} (hx : 2 * R ≤ ‖x‖) :
    |potential f x| ≤ (2 / (4 * π * ‖x‖)) * ∫ y, |f y| := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hfs
  have hb : ∀ y, ‖Phi 2 (x - y) * f y‖ ≤ (2 / (4 * π * ‖x‖)) * |f y| := by
    intro y
    by_cases hy : f y = 0
    · simp [hy]
    · have hy' : ‖y‖ < R := norm_lt_of_ne_zero hsupp hy
      have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le x y
        linarith
      have hxy0 : 0 < ‖x - y‖ := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Phi_two_eq,
        abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ (mul_pos (by positivity) hxy0) (by positivity)]
      nlinarith [Real.pi_pos]
  have h := norm_integral_le_of_norm_le (hfi.abs.const_mul (2 / (4 * π * ‖x‖)))
    (Eventually.of_forall hb)
  rw [integral_const_mul] at h
  rw [← Real.norm_eq_abs]
  exact h

/-- `Φ(x − y) = Φ(y − x)`. -/
theorem Phi_sub_comm (x y : EN 2) : Phi 2 (x - y) = Phi 2 (y - x) := by
  rw [Phi_def, Phi_def, norm_sub_rev]

/-- **The gradient of the potential outside the support, by parts**: for `supp f ⊆ B(0,R)` and
`‖x‖ ≥ 2R`, `⟪∇u(x), w⟫ = −∫_{B(0,R)} f(y) ∂_w Φ(· − x)(y) dy`. -/
theorem inner_gradient_potential_eq {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsupp : tsupport f ⊆ Metric.ball 0 R) {x : EN 2} (hx : 2 * R ≤ ‖x‖)
    (w : EN 2) :
    ⟪gradient (potential f) x, w⟫
      = -∫ y in Metric.ball (0 : EN 2) R, f y * fderiv ℝ (fun z => Phi 2 (z - x)) y w := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hDfs : HasCompactSupport (fderiv ℝ f) := hfs.fderiv (𝕜 := ℝ)
  -- Step 1: `⟪∇u(x), w⟫ = ∫ Φ(z) Df(x − z) w dz`
  have h1 : ⟪gradient (potential f) x, w⟫ = ∫ z, Phi 2 z * fderiv ℝ f (x - z) w := by
    have hg1c : Continuous (gradient f) :=
      (InnerProductSpace.toDual ℝ (EN 2)).symm.continuous.comp hDf.continuous
    have hgs1 : HasCompactSupport (gradient f) :=
      hDfs.comp_left (g := (InnerProductSpace.toDual ℝ (EN 2)).symm) (map_zero _)
    have hint' := integrable_Phi_smul_sub (m := 2) (E := EN 2) (le_refl 2) hg1c hgs1 x
    rw [gradient_potential hf hfs x, real_inner_comm, ← integral_inner hint' w]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rw [real_inner_smul_right, real_inner_comm (gradient f (x - z)) w, inner_gradient_apply]
  -- Step 2: change of variables `y = x − z`
  have h2 : ∫ z, Phi 2 z * fderiv ℝ f (x - z) w = ∫ y, Phi 2 (y - x) * fderiv ℝ f y w := by
    have := integral_sub_left_eq_self (fun z => Phi 2 z * fderiv ℝ f (x - z) w) volume x
    simp only [sub_sub_cancel] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Phi_sub_comm x y]
  -- Step 3: restriction to the ball (`Df = 0` outside `supp f`)
  have h3 : ∫ y, Phi 2 (y - x) * fderiv ℝ f y w
      = ∫ y in Metric.ball (0 : EN 2) R, Phi 2 (y - x) * fderiv ℝ f y w := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have hy' : y ∉ tsupport f := fun h => hy (hsupp h)
    have h0 : fderiv ℝ f y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hy' (tsupport_fderiv_subset ℝ h)
    rw [h0]
    simp
  -- Step 4: integration by parts on `B(0,R)`: the divergence theorem for `g = Φ(· − x) f`
  have hxne : ∀ y ∈ Metric.closedBall (0 : EN 2) R, y ≠ x := by
    intro y hy hyx
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [hyx] at hy
    linarith
  have hO : IsOpen {y : EN 2 | y ≠ x} := isOpen_ne
  have hO' : Metric.closedBall (0 : EN 2) R ⊆ {y | y ≠ x} := fun y hy => hxne y hy
  have hΦ : ContDiffOn ℝ 1 (fun z => Phi 2 (z - x)) {y : EN 2 | y ≠ x} :=
    (contDiffOn_Phi_sub le_rfl x).of_le (WithTop.coe_le_coe.mpr le_top)
  have hg : ContDiffOn ℝ 1 (fun y => Phi 2 (y - x) * f y) {y : EN 2 | y ≠ x} :=
    hΦ.mul hf1.contDiffOn
  have hdiv := BallND.divergence_theorem_ball (m := 2) (by norm_num) (0 : EN 2) hR hO hO' hg w
  -- the boundary term vanishes (`f = 0` on the sphere)
  have hS : ∫ y in Metric.sphere (0 : EN 2) R,
      (Phi 2 (y - x) * f y) * ⟪(1 / R) • (y - 0), w⟫ ∂μHE[2] = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
    have hfy : f y = 0 := by
      by_contra h
      have := norm_lt_of_ne_zero hsupp h
      linarith
    rw [hfy, mul_zero, zero_mul]
  rw [hS] at hdiv
  -- the product rule inside the volume integral
  have hprod : ∀ y ∈ Metric.ball (0 : EN 2) R,
      fderiv ℝ (fun y => Phi 2 (y - x) * f y) y w
        = Phi 2 (y - x) * fderiv ℝ f y w + f y * fderiv ℝ (fun z => Phi 2 (z - x)) y w := by
    intro y hy
    have hyx : y ≠ x := hxne y (Metric.ball_subset_closedBall hy)
    have hΦd : DifferentiableAt ℝ (fun z => Phi 2 (z - x)) y :=
      ((hΦ.differentiableOn one_ne_zero) y hyx).differentiableAt (hO.mem_nhds hyx)
    have hfd : DifferentiableAt ℝ f y := hf1.differentiable one_ne_zero y
    rw [fderiv_fun_mul hΦd hfd]
    rfl
  rw [setIntegral_congr_fun measurableSet_ball hprod] at hdiv
  -- integrability of the two pieces on the ball (continuous on the closed ball)
  have hc1 : ContinuousOn (fun y => Phi 2 (y - x) * fderiv ℝ f y w) (Metric.closedBall (0 : EN 2) R) :=
    ((hΦ.continuousOn.mono hO').mul ((hDf.continuous.clm_apply continuous_const).continuousOn))
  have hc2 : ContinuousOn (fun y => f y * fderiv ℝ (fun z => Phi 2 (z - x)) y w)
      (Metric.closedBall (0 : EN 2) R) := by
    refine hf1.continuous.continuousOn.mul ?_
    have : ContinuousOn (fderiv ℝ (fun z => Phi 2 (z - x))) (Metric.closedBall (0 : EN 2) R) :=
      ((contDiffOn_Phi_sub le_rfl x).continuousOn_fderiv_of_isOpen hO (by simp)).mono hO'
    exact this.clm_apply continuousOn_const
  have hi1 : IntegrableOn (fun y => Phi 2 (y - x) * fderiv ℝ f y w) (Metric.ball (0 : EN 2) R) :=
    (hc1.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have hi2 : IntegrableOn (fun y => f y * fderiv ℝ (fun z => Phi 2 (z - x)) y w)
      (Metric.ball (0 : EN 2) R) :=
    (hc2.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  rw [integral_add hi1 hi2] at hdiv
  rw [h1, h2, h3]
  linarith

/-- `‖∂_w Φ(· − x)(y)‖ ≤ ‖w‖/(4π ‖y − x‖²)` for `y ≠ x`. -/
theorem abs_fderiv_Phi_sub_le {x y : EN 2} (hyx : y ≠ x) (w : EN 2) :
    |fderiv ℝ (fun z => Phi 2 (z - x)) y w| ≤ ‖w‖ / (4 * π * ‖y - x‖ ^ 2) := by
  rw [← inner_gradient_apply, gradient_Phi_sub le_rfl hyx, sphereMeasure_EN2, inner_smul_left]
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
  rw [abs_mul, RCLike.conj_to_real, abs_neg, abs_of_nonneg (by positivity)]
  calc 1 / (4 * π * ‖y - x‖ ^ (2 + 1)) * |⟪y - x, w⟫|
      ≤ 1 / (4 * π * ‖y - x‖ ^ (2 + 1)) * (‖y - x‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = ‖w‖ / (4 * π * ‖y - x‖ ^ 2) := by
        field_simp

/-- **Decay of the gradient**: `‖∇u(x)‖ ≤ (∫|f|)/(π ‖x‖²)` for `‖x‖ ≥ 2R`, `supp f ⊆ B(0,R)`. -/
theorem norm_gradient_potential_le {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsupp : tsupport f ⊆ Metric.ball 0 R) {x : EN 2} (hx : 2 * R ≤ ‖x‖) :
    ‖gradient (potential f) x‖ ≤ (∫ y, |f y|) / (π * ‖x‖ ^ 2) := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfs
  set C : ℝ := (∫ y, |f y|) / (π * ‖x‖ ^ 2) with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ ∫ y, |f y| := integral_nonneg fun y => abs_nonneg _
    positivity
  -- `|⟪∇u(x), w⟫| ≤ C ‖w‖` for every `w`
  have hbound : ∀ w : EN 2, |⟪gradient (potential f) x, w⟫| ≤ C * ‖w‖ := by
    intro w
    rw [inner_gradient_potential_eq hf hfs hR hsupp hx w, abs_neg]
    have hpt : ∀ y ∈ Metric.ball (0 : EN 2) R,
        ‖f y * fderiv ℝ (fun z => Phi 2 (z - x)) y w‖ ≤ (‖w‖ / (π * ‖x‖ ^ 2)) * |f y| := by
      intro y hy
      have hyR : ‖y‖ < R := by rwa [mem_ball_zero_iff] at hy
      have hyx : y ≠ x := by
        intro h
        rw [h] at hyR
        linarith
      have hxy : ‖x‖ / 2 ≤ ‖y - x‖ := by
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at this
        linarith
      have hyx0 : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      refine mul_le_mul_of_nonneg_right ((abs_fderiv_Phi_sub_le hyx w).trans ?_) (abs_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : ‖x‖ ^ 2 ≤ 4 * ‖y - x‖ ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (norm_nonneg w) Real.pi_pos.le)
      nlinarith [h5]
    have hint : IntegrableOn (fun y => (‖w‖ / (π * ‖x‖ ^ 2)) * |f y|) (Metric.ball (0 : EN 2) R) :=
      (hfi.abs.const_mul _).integrableOn
    have h := norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_ball hpt)
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [integral_const_mul]
    have hle : ∫ y in Metric.ball (0 : EN 2) R, |f y| ≤ ∫ y, |f y| :=
      setIntegral_le_integral hfi.abs (Eventually.of_forall fun y => abs_nonneg _)
    calc ‖w‖ / (π * ‖x‖ ^ 2) * ∫ y in Metric.ball (0 : EN 2) R, |f y|
        ≤ ‖w‖ / (π * ‖x‖ ^ 2) * ∫ y, |f y| := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C * ‖w‖ := by
          rw [hC]
          ring
  -- take `w = ∇u(x)`
  have h := hbound (gradient (potential f) x)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  by_cases h0 : ‖gradient (potential f) x‖ = 0
  · rw [h0]
    exact hC0
  · have hpos : 0 < ‖gradient (potential f) x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith


/-- **`u(x) → 0` as `|x| → ∞`.** -/
theorem tendsto_potential_cocompact {f : EN 2 → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Tendsto (potential f) (cocompact (EN 2)) (𝓝 0) := by
  obtain ⟨R, hR, hsupp⟩ := hfs.isCompact.isBounded.subset_ball_lt 0 0
  set I : ℝ := ∫ y, |f y| with hI_def
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.Eventually, Metric.mem_cocompact_iff_closedBall_compl_subset (0 : EN 2)]
  refine ⟨max (2 * R) ((2 / (4 * π)) * I / ε), fun x hx => ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, max_lt_iff] at hx
  have hxpos : 0 < ‖x‖ := by linarith
  show dist (potential f x) 0 < ε
  rw [dist_zero_right, Real.norm_eq_abs]
  have h := abs_potential_le hf hfs hR hsupp hx.1.le
  have h2 := hx.2
  rw [div_lt_iff₀ hε] at h2
  calc |potential f x| ≤ 2 / (4 * π * ‖x‖) * I := h
    _ = ((2 / (4 * π)) * I) / ‖x‖ := by
        field_simp
    _ < ε := by
        rw [div_lt_iff₀ hxpos]
        linarith

/-! ### The energy identity -/

/-- The gradient of the potential is continuous (`u ∈ C²`). -/
theorem continuous_gradient_potential {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) : Continuous (gradient (potential f)) := by
  have hu2 : ContDiff ℝ 2 (potential f) := contDiff_potential (n := 2) hf hfs
  exact (InnerProductSpace.toDual ℝ (EN 2)).symm.continuous.comp (hu2.continuous_fderiv two_ne_zero)

/-- **Green's first identity for `u = Φ ∗ f` on `B(0,ρ)`**:
`∫_{B_ρ} ‖∇u‖² = ∫_{B_ρ} u f + ∫_{∂B_ρ} u ∂_ν u dS`. -/
theorem integral_ball_norm_gradient_sq_eq {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x in Metric.ball (0 : EN 2) ρ, ‖gradient (potential f) x‖ ^ 2
      = (∫ x in Metric.ball (0 : EN 2) ρ, potential f x * f x)
        + ∫ x in Metric.sphere (0 : EN 2) ρ,
            potential f x * ⟪gradient (potential f) x, (1 / ρ) • (x - 0)⟫ ∂μHE[2] := by
  have hu2 : ContDiff ℝ 2 (potential f) := contDiff_potential (n := 2) hf hfs
  have hG := BallND.green_first_identity_ball (m := 2) (by norm_num) (0 : EN 2) hρ isOpen_univ
    (subset_univ _) (hu2.of_le one_le_two).contDiffOn hu2.contDiffOn
  have hint1 : ∀ x, potential f x * laplacian (potential f) x
      + ⟪gradient (potential f) x, gradient (potential f) x⟫
        = -(potential f x * f x) + ‖gradient (potential f) x‖ ^ 2 := by
    intro x
    have h := neg_laplacian_potential hf hfs x
    have h' : laplacian (potential f) x = -f x := by linarith
    rw [real_inner_self_eq_norm_sq, h']
    ring
  simp_rw [hint1] at hG
  have hc1 : Continuous (fun x => -(potential f x * f x)) := (hu2.continuous.mul hf.continuous).neg
  have hc2 : Continuous (fun x => ‖gradient (potential f) x‖ ^ 2) :=
    (continuous_gradient_potential hf hfs).norm.pow 2
  have hi1 : IntegrableOn (fun x => -(potential f x * f x)) (Metric.ball (0 : EN 2) ρ) :=
    (hc1.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have hi2 : IntegrableOn (fun x => ‖gradient (potential f) x‖ ^ 2) (Metric.ball (0 : EN 2) ρ) :=
    (hc2.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  rw [integral_add hi1 hi2, integral_neg] at hG
  linarith

/-- **The boundary term is `O(1/ρ)`**: for `supp f ⊆ B(0,R)` and `ρ ≥ 2R`,
`|∫_{∂B_ρ} u ∂_ν u dS| ≤ (2 (∫|f|)²/π) / ρ`. -/
theorem abs_boundary_term_le {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsupp : tsupport f ⊆ Metric.ball 0 R) {ρ : ℝ} (hρ : 2 * R ≤ ρ) :
    |∫ x in Metric.sphere (0 : EN 2) ρ,
        potential f x * ⟪gradient (potential f) x, (1 / ρ) • (x - 0)⟫ ∂μHE[2]|
      ≤ (2 * (∫ y, |f y|) ^ 2 / π) / ρ := by
  have hρ0 : 0 < ρ := by linarith
  set I : ℝ := ∫ y, |f y| with hI_def
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hpt : ∀ x ∈ Metric.sphere (0 : EN 2) ρ,
      ‖potential f x * ⟪gradient (potential f) x, (1 / ρ) • (x - 0)⟫‖
        ≤ I ^ 2 / (2 * π ^ 2 * ρ ^ 3) := by
    intro x hx
    have hxρ : ‖x‖ = ρ := mem_sphere_zero_iff_norm.mp hx
    have hx2 : 2 * R ≤ ‖x‖ := by rw [hxρ]; exact hρ
    have h1 := abs_potential_le hf.continuous hfs hR hsupp hx2
    have h2 := norm_gradient_potential_le hf hfs hR hsupp hx2
    rw [hxρ] at h1 h2
    have hν : ‖(1 / ρ) • (x - 0)‖ = 1 := by
      rw [sub_zero, norm_smul, hxρ, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    have h3 : |⟪gradient (potential f) x, (1 / ρ) • (x - 0)⟫| ≤ I / (π * ρ ^ 2) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hν, mul_one]
      exact h2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |potential f x| * |⟪gradient (potential f) x, (1 / ρ) • (x - 0)⟫|
        ≤ (2 / (4 * π * ρ) * I) * (I / (π * ρ ^ 2)) :=
          mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      _ = I ^ 2 / (2 * π ^ 2 * ρ ^ 3) := by
          field_simp
          ring
  have h := norm_setIntegral_le_of_norm_le_const (muHE_sphere_lt_top (by norm_num) (0 : EN 2) hρ0) hpt
  rw [Real.norm_eq_abs, measureReal_def] at h
  have hS : (μHE[2] (Metric.sphere (0 : EN 2) ρ)).toReal = ρ ^ 2 * (4 * π) := by
    rw [← sphereMeasure_EN2]
    exact sphereMeasure_eq (0 : EN 2) hρ0
  rw [hS] at h
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

/-- Points outside `B(0,ρ)`, `ρ ≥ R`, are outside the support of `f`. -/
theorem eq_zero_of_notMem_ball {f : EN 2 → ℝ} {R : ℝ} (hsupp : tsupport f ⊆ Metric.ball 0 R)
    {ρ : ℝ} (hρ : R ≤ ρ) {x : EN 2} (hx : x ∉ Metric.ball (0 : EN 2) ρ) : f x = 0 := by
  by_contra h
  have := norm_lt_of_ne_zero hsupp h
  rw [mem_ball_zero_iff, not_lt] at hx
  linarith

/-- **`|∇u|² ∈ L¹(ℝ³)`**: the gradient decays like `‖x‖⁻²`. -/
theorem integrable_norm_gradient_sq {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) :
    Integrable (fun x : EN 2 => ‖gradient (potential f) x‖ ^ 2) := by
  obtain ⟨R, hR, hsupp⟩ := hfs.isCompact.isBounded.subset_ball_lt 0 0
  set I : ℝ := ∫ y, |f y| with hI_def
  have hI : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hg : Continuous (fun x => ‖gradient (potential f) x‖ ^ 2) :=
    (continuous_gradient_potential hf hfs).norm.pow 2
  set ρ₀ : ℝ := max (2 * R) 1 with hρ₀
  have hρ₀1 : 1 ≤ ρ₀ := le_max_right _ _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EN 2) ρ₀).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (by linarith)))
  set K : ℝ := max (16 * I ^ 2 / π ^ 2) (M * (1 + ρ₀) ^ 4) with hK_def
  have hK : ∀ x : EN 2, ‖‖gradient (potential f) x‖ ^ 2‖ ≤ K * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
    intro x
    have hpos : 0 < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg hpos.le, Real.rpow_ofNat]
    by_cases hx : ‖x‖ ≤ ρ₀
    · have h1 := hM x (by rwa [Metric.mem_closedBall, dist_zero_right])
      have h2 : (1 + ‖x‖) ^ 4 ≤ (1 + ρ₀) ^ 4 := pow_le_pow_left₀ hpos.le (by linarith) 4
      calc ‖‖gradient (potential f) x‖ ^ 2‖ ≤ M := h1
        _ = M * (1 + ‖x‖) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹ := by field_simp
        _ ≤ M * (1 + ρ₀) ^ 4 * ((1 + ‖x‖) ^ 4)⁻¹ := by gcongr
        _ ≤ K * ((1 + ‖x‖) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · have hxρ : ρ₀ < ‖x‖ := not_le.mp hx
      have hx2 : 2 * R ≤ ‖x‖ := (le_max_left _ _).trans hxρ.le
      have hx1 : 1 ≤ ‖x‖ := hρ₀1.trans hxρ.le
      have h := norm_gradient_potential_le hf hfs hR hsupp hx2
      have hsq : ‖gradient (potential f) x‖ ^ 2 ≤ (I / (π * ‖x‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      have h16 : (1 + ‖x‖) ^ 4 ≤ 16 * ‖x‖ ^ 4 := by
        have : (1 + ‖x‖) ^ 4 ≤ (2 * ‖x‖) ^ 4 := pow_le_pow_left₀ hpos.le (by linarith) 4
        linarith [this]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      calc ‖gradient (potential f) x‖ ^ 2 ≤ (I / (π * ‖x‖ ^ 2)) ^ 2 := hsq
        _ = I ^ 2 / π ^ 2 * (1 / ‖x‖ ^ 4) := by
            field_simp
        _ ≤ I ^ 2 / π ^ 2 * (16 / (1 + ‖x‖) ^ 4) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
        _ = 16 * I ^ 2 / π ^ 2 * ((1 + ‖x‖) ^ 4)⁻¹ := by
            field_simp
        _ ≤ K * ((1 + ‖x‖) ^ 4)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hfin : (Module.finrank ℝ (EN 2) : ℝ) < 4 := by
    rw [finrank_EN]
    norm_num
  have hint : Integrable (fun x : EN 2 => K * (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    (integrable_one_add_norm hfin).const_mul K
  exact hint.mono' hg.aestronglyMeasurable (Eventually.of_forall hK)

/-- **The energy identity** `∫_{ℝ³} |∇u|² dx = ∫_{ℝ³} u f dx` for the Newtonian potential
`u = Φ ∗ f` of `f ∈ C²_c(ℝ³)`. -/
theorem integral_norm_gradient_sq_eq {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) :
    ∫ x, ‖gradient (potential f) x‖ ^ 2 = ∫ x, potential f x * f x := by
  obtain ⟨R, hR, hsupp⟩ := hfs.isCompact.isBounded.subset_ball_lt 0 0
  set g : EN 2 → ℝ := fun x => ‖gradient (potential f) x‖ ^ 2 with hg_def
  set b : ℕ → ℝ := fun n => ∫ x in Metric.sphere (0 : EN 2) n,
    potential f x * ⟪gradient (potential f) x, (1 / (n : ℝ)) • (x - 0)⟫ ∂μHE[2] with hb_def
  set K : ℝ := 2 * (∫ y, |f y|) ^ 2 / π with hK_def
  have hgi := integrable_norm_gradient_sq hf hfs
  -- `∫_{B_n} g → ∫ g`
  have hE : Tendsto (fun n : ℕ => ∫ x in Metric.ball (0 : EN 2) n, g x) atTop (𝓝 (∫ x, g x)) := by
    have h := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
      (s := fun n : ℕ => Metric.ball (0 : EN 2) n) (fun _ => measurableSet_ball)
      (fun a b hab => Metric.ball_subset_ball (by exact_mod_cast hab))
      (by rw [Metric.iUnion_ball_nat]; exact hgi.integrableOn)
    rwa [Metric.iUnion_ball_nat, setIntegral_univ] at h
  -- `∫_{B_n} g = ∫ u f + b n` for `n ≥ 2R`
  have heq : ∀ᶠ n : ℕ in atTop,
      ∫ x in Metric.ball (0 : EN 2) n, g x = (∫ x, potential f x * f x) + b n := by
    rw [eventually_atTop]
    refine ⟨⌈2 * R⌉₊, fun n hn => ?_⟩
    have hn' : 2 * R ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := by linarith
    rw [integral_ball_norm_gradient_sq_eq hf hfs hn0]
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [eq_zero_of_notMem_ball hsupp (by linarith) hx, mul_zero]
  -- `b n → 0`
  have hb0 : Tendsto b atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat K)
    rw [eventually_atTop]
    refine ⟨⌈2 * R⌉₊, fun n hn => ?_⟩
    have hn' : 2 * R ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [Real.norm_eq_abs]
    exact abs_boundary_term_le hf hfs hR hsupp hn'
  have hlim : Tendsto (fun n : ℕ => ∫ x in Metric.ball (0 : EN 2) n, g x) atTop
      (𝓝 ((∫ x, potential f x * f x) + 0)) :=
    (tendsto_const_nhds.add hb0).congr' (heq.mono fun n hn => hn.symm)
  rw [add_zero] at hlim
  exact tendsto_nhds_unique hE hlim

/-- **The Coulomb energy**: `∫_{ℝ³} |∇u|² = (1/4π) ∬ f(x) f(y)/|x − y| dx dy`. -/
theorem integral_norm_gradient_sq_eq_coulomb {f : EN 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hfs : HasCompactSupport f) :
    ∫ x, ‖gradient (potential f) x‖ ^ 2
      = (1 / (4 * π)) * ∫ x, ∫ y, f x * f y / ‖x - y‖ := by
  rw [integral_norm_gradient_sq_eq hf hfs, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rw [potential_apply, ← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  ring

end Laplace.NewtonianEnergyND
