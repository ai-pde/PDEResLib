import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Green.Ball
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Poisson integral of the ball: the Dirichlet problem

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 2`, `Δ` Mathlib's
Laplacian, `σ = μHE[n - 1]` the surface measure on spheres and `K` the Poisson kernel of the ball
`B = B(0,R)` (`Green/Ball.lean`). The **Poisson integral** of boundary data `φ` continuous on
`∂B` is `u(x) = ∫_{∂B} K(x,y) φ(y) dσ(y)`.

## Main results

* `PDEResLib.Laplace.hasGradientAt_poissonIntegral`, `contDiffOn_poissonIntegral`,
  `laplacian_poissonIntegral`: `u ∈ C²(B)` is harmonic, with `∇u(x) = ∫_{∂B} φ(y) ∇ₓK(x,y) dσ(y)`
  (differentiation under the sphere integral, `hasFDerivAt_sphere_integral`);
* `PDEResLib.Laplace.tendsto_poissonIntegral`: `u(x) → φ(z)` as `x → z ∈ ∂B` (approximate
  identity);
* `PDEResLib.Laplace.continuousOn_poissonIntegral_extension`: **the Poisson integral solves the
  Dirichlet problem**: `u` extended by `φ` on `∂B` is continuous on `B̄` (Evans, Theorem 15 of
  §2.2.4).

## Implementation notes

The kernel is handled as a function of the pair `(x, y)` off the diagonal (`kernelPair`), with
the first partial derivatives `kernelD`, `kernelGrad = ∇ₓK` and `kernelD2 = Dₓ∇ₓK`; harmonicity of
`u` is `ΔₓK = 0` (`laplacian_poissonKernel`) integrated against `φ`, through the trace form
`Δu = tr D(∇u)` of the Laplacian.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian in the standard orthonormal basis `b`: `Δu(x) = ∑ᵢ ⟪D(∇u)(x) bᵢ, bᵢ⟫`. -/
private theorem laplacian_eq_sum_inner (u : E → ℝ) (x : E) :
    Δ u x = ∑ i, ⟪fderiv ℝ (gradient u) x (stdOrthonormalBasis ℝ E i),
      stdOrthonormalBasis ℝ E i⟫ := by
  rw [laplacian_eq_trace_fderiv_gradient, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

/-! ### The Poisson integral of boundary data: regularity and harmonicity -/

/-- The **Poisson integral** of boundary data `φ`: `u(x) = ∫_{∂B(0,R)} K(x,y) φ(y) dσ(y)`. -/
def poissonIntegral (R : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  ∫ y in sphere (0 : E) R, poissonKernel R x y * φ y ∂μHE[finrank ℝ E - 1]

/-- The kernel as a function of the pair `(x, y)`. -/
def kernelPair (R : ℝ) (p : E × E) : ℝ := poissonKernel R p.1 p.2

/-- The kernel is `C²` off the diagonal. -/
theorem contDiffOn_kernelPair {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ 2 (kernelPair R) (diagonal E)ᶜ := by
  show ContDiffOn ℝ 2 (fun p : E × E =>
    (R ^ 2 - ‖p.1‖ ^ 2) / ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * R *
      ‖p.1 - p.2‖ ^ finrank ℝ E)) _
  have hnum : ContDiff ℝ 2 (fun p : E × E => R ^ 2 - ‖p.1‖ ^ 2) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have hnorm : ContDiffOn ℝ 2 (fun p : E × E => ‖p.1 - p.2‖) (diagonal E)ᶜ := fun p hp =>
    ((contDiffAt_norm ℝ (sub_ne_zero.mpr hp)).comp p
      (contDiffAt_fst.sub contDiffAt_snd)).contDiffWithinAt
  refine hnum.contDiffOn.div (contDiffOn_const.mul (hnorm.pow _)) fun p hp => ?_
  haveI : Nontrivial E := ⟨⟨p.1, p.2, hp⟩⟩
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  positivity

/-- `∂ₓ K(x,y)` as a continuous linear form. -/
def kernelD (R : ℝ) (p : E × E) : E →L[ℝ] ℝ :=
  (fderiv ℝ (kernelPair R) p).comp (ContinuousLinearMap.inl ℝ E E)

/-- `∇ₓ K(x,y)`. -/
def kernelGrad (R : ℝ) (p : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (kernelD R p)

/-- `∂ₓ ∇ₓ K(x,y)`. -/
def kernelD2 (R : ℝ) (p : E × E) : E →L[ℝ] E :=
  (fderiv ℝ (kernelGrad R) p).comp (ContinuousLinearMap.inl ℝ E E)

/-- If `0 < R` and `x ≠ y`, then the Fréchet derivative of `fun x' => poissonKernel R x' y` at `x`
is `kernelD R (x, y)`. -/
theorem hasFDerivAt_kernel_fst {R : ℝ} (hR : 0 < R) {x y : E} (hxy : x ≠ y) :
    HasFDerivAt (fun x' => poissonKernel R x' y) (kernelD R (x, y)) x := by
  have hp : (x, y) ∈ (diagonal E)ᶜ := hxy
  have hd : DifferentiableAt ℝ (kernelPair R) (x, y) :=
    ((contDiffOn_kernelPair hR).differentiableOn two_ne_zero).differentiableAt
      (isClosed_diagonal.isOpen_compl.mem_nhds hp)
  exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)

/-- If `0 < R` and `x ≠ y`, then the gradient of `fun x' => poissonKernel R x' y` at `x` is
`kernelGrad R (x, y)`. -/
theorem hasGradientAt_kernel_fst {R : ℝ} (hR : 0 < R) {x y : E} (hxy : x ≠ y) :
    HasGradientAt (fun x' => poissonKernel R x' y) (kernelGrad R (x, y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, kernelGrad, LinearIsometryEquiv.apply_symm_apply]
  exact hasFDerivAt_kernel_fst hR hxy

/-- If `0 < R`, then `kernelD R` is continuously differentiable on `(diagonal E)ᶜ`. -/
theorem contDiffOn_kernelD {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ 1 (kernelD R) (diagonal E)ᶜ :=
  ((contDiffOn_kernelPair hR).fderiv_of_isOpen isClosed_diagonal.isOpen_compl
    (by norm_num)).clm_comp
    contDiffOn_const

/-- If `0 < R`, then `kernelGrad R` is continuously differentiable on `(diagonal E)ᶜ`. -/
theorem contDiffOn_kernelGrad {R : ℝ} (hR : 0 < R) :
    ContDiffOn ℝ 1 (kernelGrad R) (diagonal E)ᶜ :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn (contDiffOn_kernelD hR)

/-- If `0 < R` and `x ≠ y`, then the Fréchet derivative of `fun x' => kernelGrad R (x', y)` at `x`
is `kernelD2 R (x, y)`. -/
theorem hasFDerivAt_kernelGrad_fst {R : ℝ} (hR : 0 < R) {x y : E}
    (hxy : x ≠ y) : HasFDerivAt (fun x' => kernelGrad R (x', y)) (kernelD2 R (x, y)) x := by
  have hp : (x, y) ∈ (diagonal E)ᶜ := hxy
  have hd : DifferentiableAt ℝ (kernelGrad R) (x, y) :=
    ((contDiffOn_kernelGrad hR).differentiableOn one_ne_zero).differentiableAt
      (isClosed_diagonal.isOpen_compl.mem_nhds hp)
  exact hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)

/-- If `0 < R`, then `kernelD2 R` is continuous on `diagonal E` with respect to `ᶜ`. -/
theorem continuousOn_kernelD2 {R : ℝ} (hR : 0 < R) :
    ContinuousOn (kernelD2 R) (diagonal E)ᶜ :=
  ((contDiffOn_kernelGrad hR).continuousOn_fderiv_of_isOpen isClosed_diagonal.isOpen_compl
    le_rfl).clm_comp
    continuousOn_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Points `(x, y)` with `x ∈ B̄(x₀, (R−‖x₀‖)/2)` and `y ∈ ∂B(0,R)` are off the diagonal. -/
theorem mem_compl_diagonal_of_closedBall {R : ℝ} {x₀ : E} (hx₀ : x₀ ∈ ball (0 : E) R)
    {x : E} (hx : x ∈ closedBall x₀ ((R - ‖x₀‖) / 2)) {y : E}
    (hy : y ∈ sphere (0 : E) R) : (x, y) ∈ (diagonal E)ᶜ := by
  have hx₀R : ‖x₀‖ < R := by rwa [mem_ball, dist_zero_right] at hx₀
  have hyR : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
  rw [mem_closedBall, dist_eq_norm] at hx
  intro hxy
  have h : ‖x‖ ≤ ‖x₀‖ + (R - ‖x₀‖) / 2 := by
    have := norm_le_norm_add_norm_sub' x x₀
    linarith
  have hxy' : x = y := hxy
  rw [hxy', hyR] at h
  linarith

/-- **Differentiation under the sphere integral**: for `G : E × E → E` continuous off the
diagonal, with partial derivative `G'` in the first variable (continuous off the diagonal), and
`φ` continuous on the sphere, `x ↦ ∫_{∂B(0,R)} φ(y) • G(x,y) dσ(y)` has derivative
`∫_{∂B(0,R)} φ(y) • G'(x₀,y) dσ(y)` at every `x₀ ∈ B(0,R)`. -/
theorem hasFDerivAt_sphere_integral {R : ℝ} (hR : 0 < R) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {φ : E → ℝ}
    (hφ : ContinuousOn φ (sphere (0 : E) R)) {G : E × E → F}
    {G' : E × E → E →L[ℝ] F} (hG : ContinuousOn G (diagonal E)ᶜ)
    (hG' : ContinuousOn G' (diagonal E)ᶜ)
    (hd : ∀ p ∈ (diagonal E)ᶜ, HasFDerivAt (fun x => G (x, p.2)) (G' p) p.1)
    {x₀ : E} (hx₀ : x₀ ∈ ball (0 : E) R) :
    HasFDerivAt (fun x => ∫ y in sphere (0 : E) R, φ y • G (x, y) ∂μHE[finrank ℝ E - 1])
      (∫ y in sphere (0 : E) R, φ y • G' (x₀, y) ∂μHE[finrank ℝ E - 1]) x₀ := by
  haveI : IsFiniteMeasure ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere (0 : E) R)) :=
    isFiniteMeasure_restrict_sphere 0 hR
  have hx₀R : ‖x₀‖ < R := by rwa [mem_ball, dist_zero_right] at hx₀
  set δ : ℝ := (R - ‖x₀‖) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hKc : IsCompact (closedBall x₀ δ ×ˢ sphere (0 : E) R) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKcU : closedBall x₀ δ ×ˢ sphere (0 : E) R ⊆ (diagonal E)ᶜ := fun p hp =>
    mem_compl_diagonal_of_closedBall hx₀ hp.1 hp.2
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hG'.mono hKcU)
  obtain ⟨Mφ, hMφ⟩ := (isCompact_sphere (0 : E) R).exists_bound_of_continuousOn hφ
  have hslice : ∀ x ∈ closedBall x₀ δ,
      ContinuousOn (fun y => φ y • G (x, y)) (sphere (0 : E) R) := fun x hx =>
    hφ.smul (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => mem_compl_diagonal_of_closedBall hx₀ hx hy)
  have hslice' : ∀ x ∈ closedBall x₀ δ,
      ContinuousOn (fun y => φ y • G' (x, y)) (sphere (0 : E) R) := fun x hx =>
    hφ.smul (hG'.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => mem_compl_diagonal_of_closedBall hx₀ hx hy)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x₀ δ)
    (F' := fun x y => φ y • G' (x, y)) (bound := fun _ => Mφ * M) (ball_mem_nhds x₀ hδ)
    ?_ ?_ ?_ ?_ (integrable_const _) ?_
  · filter_upwards [ball_mem_nhds x₀ hδ] with x hx
    exact (hslice x (ball_subset_closedBall hx)).aestronglyMeasurable
      (isClosed_sphere.measurableSet)
  · exact integrableOn_sphere_of_continuousOn 0 hR (hslice x₀ (mem_closedBall_self hδ.le))
  · exact (hslice' x₀ (mem_closedBall_self hδ.le)).aestronglyMeasurable
      (isClosed_sphere.measurableSet)
  · refine ae_restrict_of_forall_mem (isClosed_sphere.measurableSet) fun y hy x hx => ?_
    rw [norm_smul]
    exact mul_le_mul (hMφ y hy) (hM (x, y) ⟨ball_subset_closedBall hx, hy⟩)
      (norm_nonneg _) ((norm_nonneg _).trans (hMφ y hy))
  · refine ae_restrict_of_forall_mem (isClosed_sphere.measurableSet) fun y hy x hx => ?_
    exact (hd (x, y)
      (mem_compl_diagonal_of_closedBall hx₀ (ball_subset_closedBall hx) hy)).const_smul
      (φ y)

/-- **Continuity of a parametric sphere integral** at interior points. -/
theorem continuousAt_sphere_integral {R : ℝ} (hR : 0 < R) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → ℝ}
    (hφ : ContinuousOn φ (sphere (0 : E) R)) {G : E × E → F}
    (hG : ContinuousOn G (diagonal E)ᶜ) {x₀ : E} (hx₀ : x₀ ∈ ball (0 : E) R) :
    ContinuousAt (fun x => ∫ y in sphere (0 : E) R, φ y • G (x, y) ∂μHE[finrank ℝ E - 1]) x₀ := by
  haveI : IsFiniteMeasure ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere (0 : E) R)) :=
    isFiniteMeasure_restrict_sphere 0 hR
  have hx₀R : ‖x₀‖ < R := by rwa [mem_ball, dist_zero_right] at hx₀
  set δ : ℝ := (R - ‖x₀‖) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hKc : IsCompact (closedBall x₀ δ ×ˢ sphere (0 : E) R) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKcU : closedBall x₀ δ ×ˢ sphere (0 : E) R ⊆ (diagonal E)ᶜ := fun p hp =>
    mem_compl_diagonal_of_closedBall hx₀ hp.1 hp.2
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hG.mono hKcU)
  obtain ⟨Mφ, hMφ⟩ := (isCompact_sphere (0 : E) R).exists_bound_of_continuousOn hφ
  have hcont : ContinuousOn (fun x => ∫ y in sphere (0 : E) R, φ y • G (x, y) ∂μHE[finrank ℝ E - 1])
      (closedBall x₀ δ) := by
    refine continuousOn_of_dominated (bound := fun _ => Mφ * M) ?_ ?_ (integrable_const _) ?_
    · intro x hx
      have : ContinuousOn (fun y => φ y • G (x, y)) (sphere (0 : E) R) :=
        hφ.smul (hG.comp (continuous_const.prodMk continuous_id).continuousOn
          fun y hy => mem_compl_diagonal_of_closedBall hx₀ hx hy)
      exact this.aestronglyMeasurable (isClosed_sphere.measurableSet)
    · intro x hx
      refine ae_restrict_of_forall_mem (isClosed_sphere.measurableSet) fun y hy => ?_
      rw [norm_smul]
      exact mul_le_mul (hMφ y hy) (hM (x, y) ⟨hx, hy⟩) (norm_nonneg _)
        ((norm_nonneg _).trans (hMφ y hy))
    · refine ae_restrict_of_forall_mem (isClosed_sphere.measurableSet) fun y hy => ?_
      refine ContinuousOn.smul continuousOn_const ?_
      exact hG.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => mem_compl_diagonal_of_closedBall hx₀ hx hy
  exact hcont.continuousAt (closedBall_mem_nhds x₀ hδ)

omit [FiniteDimensional ℝ E] in
/-- The Poisson integral as `∫ φ(y) • K(x,y)`. -/
theorem poissonIntegral_eq (R : ℝ) (φ : E → ℝ) :
    poissonIntegral R φ =
      fun x => ∫ y in sphere (0 : E) R, φ y • kernelPair R (x, y) ∂μHE[finrank ℝ E - 1] := by
  funext x
  unfold poissonIntegral
  refine setIntegral_congr_fun (isClosed_sphere.measurableSet) fun y _ => ?_
  simp only [kernelPair, smul_eq_mul, mul_comm]

/-- **The Poisson integral is differentiable** in `B(0,R)`, with
`∇u(x) = ∫_{∂B(0,R)} φ(y) ∇ₓK(x,y) dσ(y)`. -/
theorem hasGradientAt_poissonIntegral {R : ℝ} (hR : 0 < R) {φ : E → ℝ}
    (hφ : ContinuousOn φ (sphere (0 : E) R)) {x₀ : E}
    (hx₀ : x₀ ∈ ball (0 : E) R) :
    HasGradientAt (poissonIntegral R φ)
      (∫ y in sphere (0 : E) R, φ y • kernelGrad R (x₀, y) ∂μHE[finrank ℝ E - 1]) x₀ := by
  have h1 : HasFDerivAt (poissonIntegral R φ)
      (∫ y in sphere (0 : E) R, φ y • kernelD R (x₀, y) ∂μHE[finrank ℝ E - 1]) x₀ := by
    rw [poissonIntegral_eq]
    exact hasFDerivAt_sphere_integral hR hφ (G := kernelPair R) (G' := kernelD R)
      (contDiffOn_kernelPair hR).continuousOn (contDiffOn_kernelD hR).continuousOn
      (fun p hp => hasFDerivAt_kernel_fst hR hp) hx₀
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv ?_
  have hx₀R : ‖x₀‖ < R := by rwa [mem_ball, dist_zero_right] at hx₀
  have hc1 : ContinuousOn (fun y => φ y • kernelD R (x₀, y)) (sphere (0 : E) R) :=
    hφ.smul ((contDiffOn_kernelD hR).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => mem_compl_diagonal_of_closedBall hx₀ (mem_closedBall_self (by linarith)) hy)
  have hc2 : ContinuousOn (fun y => φ y • kernelGrad R (x₀, y)) (sphere (0 : E) R) :=
    hφ.smul ((contDiffOn_kernelGrad hR).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => mem_compl_diagonal_of_closedBall hx₀ (mem_closedBall_self (by linarith)) hy)
  have hint : IntegrableOn (fun y => φ y • kernelD R (x₀, y)) (sphere (0 : E) R)
      μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR hc1
  have hint' : IntegrableOn (fun y => φ y • kernelGrad R (x₀, y)) (sphere (0 : E) R)
      μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR hc2
  ext v
  rw [ContinuousLinearMap.integral_apply hint v, InnerProductSpace.toDual_apply_apply,
    real_inner_comm, ← integral_inner hint' v]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [_root_.smul_apply, real_inner_smul_right, real_inner_comm, kernelGrad,
    InnerProductSpace.toDual_symm_apply, smul_eq_mul]

/-- **The Poisson integral is harmonic** in `B(0,R)` (every dimension). -/
theorem laplacian_poissonIntegral {R : ℝ} (hR : 0 < R) {φ : E → ℝ}
    (hφ : ContinuousOn φ (sphere (0 : E) R)) {x₀ : E}
    (hx₀ : x₀ ∈ ball (0 : E) R) :
    Δ (poissonIntegral R φ) x₀ = 0 := by
  have hev : gradient (poissonIntegral R φ)
      =ᶠ[𝓝 x₀] fun x =>
        ∫ y in sphere (0 : E) R, φ y • kernelGrad R (x, y) ∂μHE[finrank ℝ E - 1] := by
    filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
    exact (hasGradientAt_poissonIntegral hR hφ hx).gradient
  have h2 := hasFDerivAt_sphere_integral hR hφ (G := kernelGrad R) (G' := kernelD2 R)
    (contDiffOn_kernelGrad hR).continuousOn (continuousOn_kernelD2 hR)
    (fun p hp => hasFDerivAt_kernelGrad_fst hR hp) hx₀
  have hx₀R : ‖x₀‖ < R := by rwa [mem_ball, dist_zero_right] at hx₀
  have hc3 : ContinuousOn (fun y => φ y • kernelD2 R (x₀, y)) (sphere (0 : E) R) :=
    hφ.smul ((continuousOn_kernelD2 hR).comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => mem_compl_diagonal_of_closedBall hx₀ (mem_closedBall_self (by linarith)) hy)
  have hint : IntegrableOn (fun y => φ y • kernelD2 R (x₀, y)) (sphere (0 : E) R)
      μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR hc3
  rw [laplacian_eq_sum_inner, hev.fderiv_eq, h2.fderiv]
  set b := stdOrthonormalBasis ℝ E with hb
  have h3 : ∀ i,
      ⟪(∫ y in sphere (0 : E) R, φ y • kernelD2 R (x₀, y) ∂μHE[finrank ℝ E - 1]) (b i), b i⟫
      = ∫ y in sphere (0 : E) R, φ y * ⟪kernelD2 R (x₀, y) (b i), b i⟫ ∂μHE[finrank ℝ E - 1] := by
    intro i
    rw [ContinuousLinearMap.integral_apply hint (b i), real_inner_comm (b i),
      ← integral_inner (hint.apply_continuousLinearMap (b i)) (b i)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [_root_.smul_apply, real_inner_smul_right,
      real_inner_comm (kernelD2 R (x₀, y) (b i)) (b i)]
  simp_rw [h3]
  have hint_i : ∀ i, IntegrableOn (fun y => φ y * ⟪kernelD2 R (x₀, y) (b i), b i⟫)
      (sphere (0 : E) R) μHE[finrank ℝ E - 1] := by
    intro i
    have := (hint.apply_continuousLinearMap (b i)).inner_const (𝕜 := ℝ) (b i)
    refine this.congr (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [_root_.smul_apply, real_inner_smul_left]
  rw [← integral_finsetSum _ fun i _ => hint_i i]
  have h4 : ∀ y ∈ sphere (0 : E) R,
      ∑ i, φ y * ⟪kernelD2 R (x₀, y) (b i), b i⟫ = 0 := by
    intro y hy
    rw [← Finset.mul_sum]
    have hxy : x₀ ≠ y := (ne_of_mem_ball_of_mem_sphere hx₀ hy).symm
    have hgK : gradient (fun x' => poissonKernel R x' y)
        =ᶠ[𝓝 x₀] fun x => kernelGrad R (x, y) := by
      filter_upwards [isOpen_ne.mem_nhds hxy] with x hx
      exact (hasGradientAt_kernel_fst hR hx).gradient
    have hlap := laplacian_poissonKernel hy hxy
    rw [laplacian_eq_sum_inner, hgK.fderiv_eq, (hasFDerivAt_kernelGrad_fst hR hxy).fderiv] at hlap
    rw [hlap, mul_zero]
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet) h4, integral_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `C²` regularity from a gradient with a continuous derivative. -/
theorem contDiffOn_two_of_gradient {s : Set E} (hs : IsOpen s) {u : E → ℝ} {g : E → E}
    {D₂ : E → E →L[ℝ] E} (h₁ : ∀ x ∈ s, HasGradientAt u (g x) x)
    (h₂ : ∀ x ∈ s, HasFDerivAt g (D₂ x) x) (hc : ContinuousOn D₂ s) : ContDiffOn ℝ 2 u s := by
  have hg : ContDiffOn ℝ 1 g s := by
    have h01 : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
    rw [h01, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (h₂ x hx).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact hc.congr fun x hx => (h₂ x hx).fderiv
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) s := by
    have : ContDiffOn ℝ 1 (fun x => (InnerProductSpace.toDual ℝ E) (g x)) s :=
      (InnerProductSpace.toDual ℝ E).contDiff.comp_contDiffOn hg
    refine this.congr fun x hx => ?_
    have := (h₁ x hx).hasFDerivAt.fderiv
    exact this
  have h12 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  rw [h12, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  exact ⟨fun x hx => (h₁ x hx).differentiableAt.differentiableWithinAt,
    fun h => absurd h (by simp), hfd⟩

/-- **`C²` regularity of the Poisson integral** in `B(0,R)` (every dimension). -/
theorem contDiffOn_poissonIntegral {R : ℝ} (hR : 0 < R) {φ : E → ℝ}
    (hφ : ContinuousOn φ (sphere (0 : E) R)) :
    ContDiffOn ℝ 2 (poissonIntegral R φ) (ball (0 : E) R) := by
  refine contDiffOn_two_of_gradient isOpen_ball
    (g := fun x => ∫ y in sphere (0 : E) R, φ y • kernelGrad R (x, y) ∂μHE[finrank ℝ E - 1])
    (D₂ := fun x => ∫ y in sphere (0 : E) R, φ y • kernelD2 R (x, y) ∂μHE[finrank ℝ E - 1])
    (fun x hx => hasGradientAt_poissonIntegral hR hφ hx) (fun x hx => ?_) fun x hx => ?_
  · exact hasFDerivAt_sphere_integral hR hφ (G := kernelGrad R) (G' := kernelD2 R)
      (contDiffOn_kernelGrad hR).continuousOn (continuousOn_kernelD2 hR)
      (fun p hp => hasFDerivAt_kernelGrad_fst hR hp) hx
  · exact (continuousAt_sphere_integral hR hφ (continuousOn_kernelD2 hR) hx).continuousWithinAt

/-! ### Boundary values of the Poisson integral -/

/-- **Boundary behaviour of the Poisson integral** (approximate identity): for `φ` continuous on
`∂B(0,R)` and `z ∈ ∂B(0,R)`, `u(x) = ∫_{∂B} K(x,y) φ(y) dσ(y) → φ(z)` as `x → z`, `x ∈ B(0,R)`. -/
theorem tendsto_poissonIntegral (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) {φ : E → ℝ}
    (hφ : ContinuousOn φ (sphere (0 : E) R)) {z : E}
    (hz : z ∈ sphere (0 : E) R) :
    Tendsto (poissonIntegral R φ) (𝓝[ball (0 : E) R] z) (𝓝 (φ z)) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hσ : 0 < (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) :=
      measureReal_sphere_pos 0 one_pos
  have hzR : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
  haveI : IsFiniteMeasure ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere (0 : E) R)) :=
    isFiniteMeasure_restrict_sphere 0 hR
  have hsph : (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 R) =
      R ^ (finrank ℝ E - 1) * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) :=
    measureReal_sphere_eq_mul _ 0 hR
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : E) R).exists_bound_of_continuousOn hφ
  set M : ℝ := max M₀ 0 with hMdef
  have hM : ∀ y ∈ sphere (0 : E) R, |φ y| ≤ M := fun y hy =>
    (hM₀ y hy).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  rw [tendsto_nhdsWithin_nhds]
  intro ε hε
  -- uniform continuity of `φ` on the sphere
  obtain ⟨η, hη, hηφ⟩ := uniformContinuousOn_iff.mp
    ((isCompact_sphere (0 : E) R).uniformContinuousOn_of_continuous hφ) (ε / 2) (by positivity)
  set A : ℝ := 4 * M * R ^ (finrank ℝ E - 1) / (η / 2) ^ finrank ℝ E with hAdef
  have hA0 : 0 ≤ A := by positivity
  refine ⟨min (η / 2) (ε / (4 * (A + 1))), lt_min (by positivity) (by positivity),
    fun x hx hxz => ?_⟩
  have hxz1 : dist x z < η / 2 := hxz.trans_le (min_le_left _ _)
  have hxz2 : dist x z < ε / (4 * (A + 1)) := hxz.trans_le (min_le_right _ _)
  rw [dist_eq_norm] at hxz1 hxz2
  have hxR : ‖x‖ < R := by rwa [mem_ball, dist_zero_right] at hx
  -- the far-field bound of the kernel
  set c : ℝ := (R ^ 2 - ‖x‖ ^ 2) /
    ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) * R * (η / 2) ^ finrank ℝ E) with hcdef
  have hc0 : 0 ≤ c := by
    have : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    positivity
  have hfar : ∀ y ∈ sphere (0 : E) R, η ≤ ‖y - z‖ → poissonKernel R x y ≤ c := by
    intro y hy hyz
    have h1 : η / 2 ≤ ‖x - y‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub y x z
      rw [norm_sub_rev y x] at this
      linarith
    have hnum : 0 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    unfold poissonKernel
    apply div_le_div_of_nonneg_left hnum (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
  -- `c` is small: `R² − ‖x‖² ≤ 2R ‖x − z‖`
  have hRm : R ^ (finrank ℝ E - 1) = R * R ^ (finrank ℝ E - 2) := by
    rw [← pow_succ', show finrank ℝ E - 2 + 1 = finrank ℝ E - 1 by omega]
  have hη' : 0 < (η / 2) ^ finrank ℝ E := by positivity
  have hc' : c * (R ^ (finrank ℝ E - 1) * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))
      = (R ^ 2 - ‖x‖ ^ 2) * R ^ (finrank ℝ E - 2) / (η / 2) ^ finrank ℝ E := by
    rw [hcdef, hRm]
    field_simp
  have hcsmall : 2 * M * c * (R ^ (finrank ℝ E - 1) *
      (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1)) ≤ A * ‖x - z‖ := by
    have h1 : R - ‖x‖ ≤ ‖x - z‖ := by
      have := norm_sub_norm_le z x
      rw [norm_sub_rev, hzR] at this
      linarith
    have h2 : R ^ 2 - ‖x‖ ^ 2 ≤ 2 * R * ‖x - z‖ := by
      have : R ^ 2 - ‖x‖ ^ 2 = (R - ‖x‖) * (R + ‖x‖) := by ring
      rw [this]
      have hRx : R + ‖x‖ ≤ 2 * R := by linarith
      have hnn : 0 ≤ R - ‖x‖ := by linarith
      calc (R - ‖x‖) * (R + ‖x‖) ≤ ‖x - z‖ * (2 * R) :=
            mul_le_mul h1 hRx (by positivity) (norm_nonneg _)
        _ = 2 * R * ‖x - z‖ := by ring
    have h2M : 0 ≤ 2 * M := by linarith
    calc 2 * M * c * (R ^ (finrank ℝ E - 1) * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))
        = 2 * M * ((R ^ 2 - ‖x‖ ^ 2) * R ^ (finrank ℝ E - 2) / (η / 2) ^ finrank ℝ E) := by
          rw [mul_assoc, hc']
      _ ≤ 2 * M * ((2 * R * ‖x - z‖) * R ^ (finrank ℝ E - 2) / (η / 2) ^ finrank ℝ E) := by
          refine mul_le_mul_of_nonneg_left ?_ h2M
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hη'.le
      _ = A * ‖x - z‖ := by rw [hAdef, hRm]; ring
  -- `u x − φ z = ∫ K(x,y)(φ(y) − φ(z))`
  have hKc : ContinuousOn (poissonKernel R x) (sphere (0 : E) R) :=
    continuousOn_poissonKernel_sphere hR hx
  have hint1 : IntegrableOn (fun y => poissonKernel R x y * φ y) (sphere (0 : E) R)
      μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR (hKc.mul hφ)
  have hint2 : IntegrableOn (fun y => poissonKernel R x y * φ z) (sphere (0 : E) R)
      μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR (hKc.mul continuousOn_const)
  have hdiff : poissonIntegral R φ x - φ z
      = ∫ y in sphere (0 : E) R, poissonKernel R x y * (φ y - φ z) ∂μHE[finrank ℝ E - 1] := by
    have h1 : ∫ y in sphere (0 : E) R, poissonKernel R x y * φ z ∂μHE[finrank ℝ E - 1] = φ z := by
      rw [integral_mul_const, integral_poissonKernel hR hx, one_mul]
    calc poissonIntegral R φ x - φ z
        = (∫ y in sphere (0 : E) R, poissonKernel R x y * φ y ∂μHE[finrank ℝ E - 1])
          - ∫ y in sphere (0 : E) R, poissonKernel R x y * φ z ∂μHE[finrank ℝ E - 1] := by
          rw [h1]; rfl
      _ = ∫ y in sphere (0 : E) R, poissonKernel R x y * (φ y - φ z) ∂μHE[finrank ℝ E - 1] := by
          rw [← integral_sub hint1 hint2]
          refine setIntegral_congr_fun (isClosed_sphere.measurableSet) fun y _ => ?_
          ring
  -- the dominating function
  have hbound_int : IntegrableOn (fun y => poissonKernel R x y * (ε / 2) + 2 * M * c)
      (sphere (0 : E) R) μHE[finrank ℝ E - 1] :=
    integrableOn_sphere_of_continuousOn 0 hR ((hKc.mul continuousOn_const).add
          continuousOn_const)
  have hpt : ∀ y ∈ sphere (0 : E) R,
      ‖poissonKernel R x y * (φ y - φ z)‖ ≤ poissonKernel R x y * (ε / 2) + 2 * M * c := by
    intro y hy
    have hK0 : 0 ≤ poissonKernel R x y := poissonKernel_nonneg hR hx hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
    by_cases hyz : ‖y - z‖ < η
    · have := hηφ y hy z hz (by rwa [dist_eq_norm])
      rw [Real.dist_eq] at this
      have : poissonKernel R x y * |φ y - φ z| ≤ poissonKernel R x y * (ε / 2) :=
        mul_le_mul_of_nonneg_left this.le hK0
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM0) hc0]
    · have hKc' := hfar y hy (not_lt.mp hyz)
      have habs : |φ y - φ z| ≤ 2 * M := by
        calc |φ y - φ z| ≤ |φ y| + |φ z| := abs_sub _ _
          _ ≤ M + M := add_le_add (hM y hy) (hM z hz)
          _ = 2 * M := by ring
      calc poissonKernel R x y * |φ y - φ z| ≤ c * (2 * M) :=
            mul_le_mul hKc' habs (abs_nonneg _) hc0
        _ ≤ poissonKernel R x y * (ε / 2) + 2 * M * c := by
            have : 0 ≤ poissonKernel R x y * (ε / 2) := by positivity
            linarith
  have hest : ‖poissonIntegral R φ x - φ z‖ ≤
      ε / 2 + 2 * M * c * (R ^ (finrank ℝ E - 1) * μHE[finrank ℝ E - 1].real
      (sphere (0 : E) 1)) := by
    rw [hdiff]
    refine (norm_integral_le_of_norm_le hbound_int
      (ae_restrict_of_forall_mem (isClosed_sphere.measurableSet) hpt)).trans (le_of_eq ?_)
    have hKint : IntegrableOn (fun y => poissonKernel R x y * (ε / 2)) (sphere (0 : E) R)
        μHE[finrank ℝ E - 1] :=
      integrableOn_sphere_of_continuousOn 0 hR (hKc.mul continuousOn_const)
    rw [integral_add hKint (integrableOn_const (C := 2 * M * c)
        (euclideanHausdorffMeasure_sphere_lt_top 0 hR).ne),
      integral_mul_const,
      integral_poissonKernel hR hx, one_mul, setIntegral_const, hsph, smul_eq_mul]
    ring
  -- conclude
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  have hAx : A * ‖x - z‖ ≤ ε / 4 := by
    calc A * ‖x - z‖ ≤ A * (ε / (4 * (A + 1))) := mul_le_mul_of_nonneg_left hxz2.le hA0
      _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  linarith

open Classical in
/-- **The Poisson integral solves the Dirichlet problem**: for `φ` continuous on `∂B(0,R)`, the
function equal to `u = ∫_{∂B} K(·,y) φ(y) dσ(y)` in `B(0,R)` and to `φ` on `∂B(0,R)` is continuous
on `B̄(0,R)` (and `u ∈ C²(B(0,R))` is harmonic there, by `contDiffOn_poissonIntegral` and
`laplacian_poissonIntegral`). -/
theorem continuousOn_poissonIntegral_extension (hn : 2 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R)
    {φ : E → ℝ} (hφ : ContinuousOn φ (sphere (0 : E) R)) :
    ContinuousOn (fun x => if x ∈ ball (0 : E) R then poissonIntegral R φ x else φ x)
      (closedBall (0 : E) R) := by
  set u : E → ℝ := fun x => if x ∈ ball (0 : E) R then poissonIntegral R φ x else φ x
    with hudef
  intro x hx
  by_cases hxb : x ∈ ball (0 : E) R
  · -- interior points
    have hc : ContinuousAt (poissonIntegral R φ) x :=
      (contDiffOn_poissonIntegral hR hφ).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hxb)
    have hev : u =ᶠ[𝓝 x] poissonIntegral R φ := by
      filter_upwards [isOpen_ball.mem_nhds hxb] with y hy
      simp only [hudef, if_pos hy]
    exact (hc.congr hev.symm).continuousWithinAt
  · -- boundary points
    have hxs : x ∈ sphere (0 : E) R := by
      rw [mem_closedBall] at hx
      rw [mem_ball, not_lt] at hxb
      exact mem_sphere.mpr (le_antisymm hx hxb)
    have hux : u x = φ x := by simp only [hudef, if_neg hxb]
    show Tendsto u (𝓝[closedBall (0 : E) R] x) (𝓝 (u x))
    rw [hux, ← ball_union_sphere, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · refine (tendsto_poissonIntegral hn hR hφ hxs).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [hudef, if_pos hy]
    · refine (hφ.continuousWithinAt hxs).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y ∉ ball (0 : E) R := fun h => by
        rw [mem_ball, dist_zero_right] at h
        rw [mem_sphere_zero_iff_norm] at hy
        linarith
      simp only [hudef, if_neg hy']


end PDEResLib.Laplace
