import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.MeanValue.Basic
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# Subharmonic functions: maximum principles, Bochner identity and bounds for `f²`

Let `E` be a finite-dimensional real inner product space of dimension `n` and `Δ` Mathlib's
Laplacian. A `C²` function `u` on an open set `O` is *subharmonic* when `0 ≤ Δu` on `O`. If
`f ∈ C²(O)` satisfies `f Δf ≥ 0` on `O` (for instance `Δf = c f` with `c ≥ 0`), then
`Δ(f²) = 2‖∇f‖² + 2 f Δf ≥ 0`, so `f²` is subharmonic and the sub-mean-value inequality gives the
interior bound `f(c)² ≤ ⨍_{B(c,r)} f² ≤ |B(c,r)|⁻¹ ∫_B f²`.

## Main results

* `PDEResLib.Laplace.eqOn_ball_of_le_of_eq`: local rigidity, a subharmonic `u ≤ M` with `u c = M`
  is `≡ M` on every ball `B(c,r)` with `closedBall c r ⊆ O`;
* `PDEResLib.Laplace.eq_of_le_of_eq_of_isPreconnected`: the **strong maximum principle** on a
  connected open set (the weak maximum principle is in `MaximumPrinciple/Weak`);
* `PDEResLib.Laplace.laplacian_sq`: `Δ(f²) = 2‖∇f‖² + 2 f Δf`;
* `PDEResLib.Laplace.laplacian_norm_sq_gradient`: the **Bochner-type identity**
  `Δ‖∇u‖² = 2 Σᵢⱼ (∂ᵢ∂ⱼu)² + 2 ⟪∇u, ∇Δu⟫`, and
  `PDEResLib.Laplace.laplacian_norm_sq_gradient_nonneg`: `‖∇u‖²` is subharmonic for harmonic `u`;
* `PDEResLib.Laplace.integral_ball_eq_smul_unitBall`: `∫_{B(c,r)} f = rⁿ ∫_{B(0,1)} f(c + r z) dz`,
  and `PDEResLib.Laplace.hasDerivAt_normalized_sphericalMean`: the derivative of the normalised
  spherical mean, `M'(r) = (r/n) ⨍_{B(0,1)} Δu(c + r z) dz`;
* `PDEResLib.Laplace.lt_sphericalMean_of_laplacian_pos`,
  `PDEResLib.Laplace.lt_sphere_average_of_laplacian_pos`: the strict sub-mean-value inequality
  for `0 < Δu`;
* `PDEResLib.Laplace.laplacian_sq_nonneg_of_mul_laplacian_nonneg`: `Δ(f²) ≥ 0` where `f Δf ≥ 0`;
* `PDEResLib.Laplace.sq_le_ball_average_of_mul_laplacian_nonneg`,
  `PDEResLib.Laplace.sq_le_of_mul_laplacian_nonneg_of_ball_subset`: the interior bounds for `f²`;
* `PDEResLib.Laplace.sq_le_of_laplacian_eq_self_unitBall`: an `L²(B₁)`-normalised solution of
  `Δf = f` on the unit ball is bounded on `B_{1/2}` by a constant depending only on `E`.
-/

noncomputable section

namespace PDEResLib.Laplace

section Subharmonic

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped ENNReal RealInnerProductSpace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Maximum principles -/

/-- **Local rigidity**: if `u` is subharmonic on `O`, `u ≤ M` on `O` and `u c = M`, then `u ≡ M` on
every ball `B(c,r)` with `closedBall c r ⊆ O`. -/
theorem eqOn_ball_of_le_of_eq {O : Set E} (hO : IsOpen O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hsub : ∀ x ∈ O, 0 ≤ Δ u x) {M : ℝ} (hle : ∀ x ∈ O, u x ≤ M) {c : E} (hc : u c = M) {r : ℝ}
    (hr : 0 < r) (hB : closedBall c r ⊆ O) : ∀ x ∈ ball c r, u x = M := by
  have hcont : ContinuousOn u (closedBall c r) := hu.continuousOn.mono hB
  have hu_int : IntegrableOn u (ball c r) :=
    (hcont.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hmv := subharmonic_le_ball_average hO (ball_subset_closedBall.trans hB) hu hsub hcont hr
  have hle' : ∀ x ∈ ball c r, u x ≤ M := fun x hx => hle x (hB (ball_subset_closedBall hx))
  have hzero : ∫ x in ball c r, (M - u x) = 0 := by
    have hge : 0 ≤ ∫ x in ball c r, (M - u x) :=
      setIntegral_nonneg isOpen_ball.measurableSet fun x hx => sub_nonneg.mpr (hle' x hx)
    have h1 := measure_smul_setAverage (μ := volume) u (s := ball c r) measure_ball_lt_top.ne
    rw [integral_sub (integrableOn_const (C := M) measure_ball_lt_top.ne) hu_int, setIntegral_const,
      ← h1, smul_eq_mul, smul_eq_mul] at hge ⊢
    rw [hc] at hmv
    nlinarith [measureReal_nonneg (μ := (volume : Measure E)) (s := ball c r)]
  have hae : (fun x => M - u x) =ᵐ[volume.restrict (ball c r)] fun _ => (0 : ℝ) :=
    (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' isOpen_ball.measurableSet).mpr
      (ae_of_all _ fun x hx => sub_nonneg.mpr (hle' x hx)))
      ((integrableOn_const (C := M) measure_ball_lt_top.ne).sub hu_int)).mp hzero
  have heq : EqOn (fun x => M - u x) (fun _ => (0 : ℝ)) (ball c r) :=
    Measure.eqOn_of_ae_eq hae (continuousOn_const.sub (hcont.mono ball_subset_closedBall))
      continuousOn_const (by rw [isOpen_ball.interior_eq]; exact subset_closure)
  intro x hx
  linarith [heq hx]

/-- The set where a subharmonic `u ≤ M` attains `M` is open. -/
private theorem isOpen_setOf_eq {O : Set E} (hO : IsOpen O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hsub : ∀ x ∈ O, 0 ≤ Δ u x) {M : ℝ} (hle : ∀ x ∈ O, u x ≤ M) :
    IsOpen {x | x ∈ O ∧ u x = M} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨hxO, hxM⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO x hxO
  refine ⟨ε / 2, by positivity, fun y hy => ⟨hεO (ball_subset_ball (by linarith) hy), ?_⟩⟩
  exact eqOn_ball_of_le_of_eq hO hu hsub hle hxM (by positivity)
    ((closedBall_subset_ball (by linarith)).trans hεO) y hy

/-- **Strong maximum principle for subharmonic functions**: on a connected open set `O`, a
subharmonic `u ≤ M` attaining the value `M` at a point of `O` is identically `M`. -/
theorem eq_of_le_of_eq_of_isPreconnected {O : Set E} (hO : IsOpen O) (hconn : IsPreconnected O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ Δ u x) {M : ℝ}
    (hle : ∀ x ∈ O, u x ≤ M) {c : E} (hcO : c ∈ O) (hM : u c = M) : ∀ x ∈ O, u x = M := by
  have hsub' : O ⊆ {x | x ∈ O ∧ u x = M} := by
    refine hconn.subset_of_closure_inter_subset (isOpen_setOf_eq hO hu hsub hle) ⟨c, hcO, hcO, hM⟩
      ?_
    rintro x ⟨hxcl, hxO⟩
    refine ⟨hxO, le_antisymm (hle x hxO) ?_⟩
    exact ContinuousWithinAt.closure_le (f := fun _ => M) (g := u) hxcl continuousWithinAt_const
      ((hu.continuousOn x hxO).mono fun y hy => hy.1) fun y hy => hy.2.ge
  exact fun x hx => (hsub' hx).2

/-! ### The Laplacian of squares and the Bochner identity -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ(f²)(x) = 2 ‖∇f(x)‖² + 2 f(x) Δf(x)` for `f` `C²` at `x`. -/
theorem laplacian_sq {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    Δ (fun y => f y ^ 2) x = 2 * ‖gradient f x‖ ^ 2 + 2 * f x * Δ f x := by
  rw [PDEResLib.Laplace.laplacian_comp (φ := fun s : ℝ => s ^ 2) (contDiff_id.pow 2).contDiffAt hf]
  have h1 : deriv (fun s : ℝ => s ^ 2) = fun s => 2 * s := by
    funext s
    simp
  rw [h1]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Bochner-type identity**: for `u` `C³` at `x`,
`Δ‖∇u‖²(x) = 2 Σᵢⱼ (∂ᵢ∂ⱼu(x))² + 2 ⟪∇u(x), ∇(Δu)(x)⟫`, where `∂ᵢ∂ⱼu(x) = D²u(x)[eⱼ, eᵢ]` in the
standard orthonormal basis. -/
theorem laplacian_norm_sq_gradient {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 3 u x) :
    Δ (fun y => ‖gradient u y‖ ^ 2) x =
      2 * ∑ i, ∑ j, (fderiv ℝ (fderiv ℝ u) x (stdOrthonormalBasis ℝ E j)
          (stdOrthonormalBasis ℝ E i)) ^ 2 + 2 * ⟪gradient u x, gradient (Δ u) x⟫ := by
  set e := stdOrthonormalBasis ℝ E with he
  have hv : (fun y => ‖gradient u y‖ ^ 2) = ∑ i, fun y => (fderiv ℝ u y (e i)) ^ 2 := by
    funext y
    rw [← e.sum_sq_inner_right (gradient u y), Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, inner_gradient_left]
  have hD2 : ContDiffAt ℝ 2 (fderiv ℝ u) x := hu.fderiv_right (m := 2) (by norm_num)
  have hdi : ∀ i, ContDiffAt ℝ 2 (fun y => fderiv ℝ u y (e i)) x := fun i =>
    hD2.clm_apply contDiffAt_const
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x := hD2.differentiableAt (by norm_num)
  rw [hv, PDEResLib.Laplace.laplacian_finset_sum _ _ fun i _ => (hdi i).pow 2]
  have hterm : ∀ i, Δ (fun y => (fderiv ℝ u y (e i)) ^ 2) x =
      2 * ∑ j, (fderiv ℝ (fderiv ℝ u) x (e j) (e i)) ^ 2 +
        2 * fderiv ℝ u x (e i) * fderiv ℝ (Δ u) x (e i) := by
    intro i
    rw [laplacian_sq (hdi i), Laplace.laplacian_fderiv_apply hu (e i), ← e.sum_sq_inner_right]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm, inner_gradient_left, PDEResLib.Laplace.fderiv_apply_const hD]
  simp only [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  rw [← e.sum_inner_mul_inner (gradient u x) (gradient (Δ u) x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_gradient_left, real_inner_comm, inner_gradient_left]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- **`‖∇u‖²` is subharmonic for harmonic `u`**: if `u` is `C³` at `x` and `Δu = 0` near `x`, then
`Δ‖∇u‖²(x) = 2 Σᵢⱼ (∂ᵢ∂ⱼu(x))² ≥ 0`. -/
theorem laplacian_norm_sq_gradient_nonneg {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 3 u x)
    (hharm : Δ u =ᶠ[𝓝 x] 0) : 0 ≤ Δ (fun y => ‖gradient u y‖ ^ 2) x := by
  rw [laplacian_norm_sq_gradient hu, hharm.gradient_eq,
    show gradient (0 : E → ℝ) x = 0 from gradient_fun_const x 0, inner_zero_right, mul_zero,
    add_zero]
  positivity

omit [MeasurableSpace E] [BorelSpace E] in
/-- `‖∇u‖²` is `C^k` on an open set where `u` is `C^{k+1}`. -/
theorem contDiffOn_norm_sq_gradient {O : Set E} (hO : IsOpen O) {u : E → ℝ} {k : ℕ}
    (hu : ContDiffOn ℝ (k + 1) u O) : ContDiffOn ℝ k (fun y => ‖gradient u y‖ ^ 2) O :=
  ((toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (hu.fderiv_of_isOpen hO le_rfl) :).norm_sq ℝ

/-! ### Scaling of ball integrals and the normalised spherical mean -/

/-- **Scaling law for ball integrals**: `∫_{B(c,r)} f = rⁿ ∫_{B(0,1)} f(c + r z) dz`. -/
theorem integral_ball_eq_smul_unitBall (c : E) {r : ℝ} (hr : 0 < r) (f : E → ℝ) :
    ∫ x in ball c r, f x = r ^ finrank ℝ E * ∫ z in ball (0 : E) 1, f (c + r • z) := by
  have ht : ∫ x in ball c r, f x = ∫ z in ball (0 : E) r, f (c + z) := by
    rw [← (measurePreserving_add_left volume c).setIntegral_preimage_emb
      (measurableEmbedding_addLeft c) f (ball c r)]
    congr 1
    ext z
    simp
  rw [ht, Measure.setIntegral_comp_smul_of_pos volume (fun z => f (c + z)) (ball (0 : E) 1) hr,
    smul_unitBall hr.ne', Real.norm_of_nonneg hr.le, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- **Derivative of the normalised spherical mean**: for `u` `C²` on an open set containing
`closedBall c r`, `0 < r`,
`d/dr ⨍_{S(0,1)} u(c + r z) dσ(z) = (r / n) ⨍_{B(0,1)} Δu(c + r z) dz`. -/
theorem hasDerivAt_normalized_sphericalMean [Nontrivial E] {O : Set E} (hO : IsOpen O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {c : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ O) :
    HasDerivAt (fun ρ : ℝ => ⨍ z in sphere (0 : E) 1, u (c + ρ • z) ∂μHE[finrank ℝ E - 1])
      ((r / finrank ℝ E) * ⨍ z in ball (0 : E) 1, Δ u (c + r • z)) r := by
  obtain ⟨R, hrR, hBR⟩ := exists_closedBall_subset hO hr.le hB
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have hS : (finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 1) =
      (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) := by
    simpa using finrank_mul_measureReal_ball (0 : E) one_pos
  have hvol : (volume : Measure E).real (ball 0 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne).ne'
  have hpow : r ^ finrank ℝ E = r * r ^ (finrank ℝ E - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel finrank_pos]
  have h := (hasDerivAt_sphericalMean_laplacian hO hBR hu hr hrR).const_mul
    ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))⁻¹
  simp only [setAverage_eq, smul_eq_mul]
  refine h.congr_deriv ?_
  rw [integral_ball_eq_smul_unitBall c hr, ← hS, hpow]
  have hr' : r ^ (finrank ℝ E - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp

/-! ### Strict sub-mean-value inequality for strictly subharmonic functions -/

/-- **Strict spherical sub-mean-value inequality**, unnormalised form: if `0 < Δu` on `O` and
`closedBall c r ⊆ O`, `0 < r`, then `u(c) σ(S(0,1)) < ψ(r) = ∫_{S(0,1)} u(c + rω) dσ`. -/
theorem lt_sphericalMean_of_laplacian_pos {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ}
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hpos : ∀ x ∈ O, 0 < Δ u x) (hr : 0 < r) :
    u c * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) < sphericalMean u c r := by
  obtain ⟨R, hrR, hBR⟩ := exists_closedBall_subset hO hr.le hB
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (sphericalMean u c) _ hr
    (continuousOn_sphericalMean hO hBR (hu.of_le (by norm_num)) le_rfl hrR)
    fun t ht => hasDerivAt_sphericalMean_laplacian hO hBR hu ht.1 (by linarith [ht.2])
  have htO : closedBall c t ⊆ O := (closedBall_subset_closedBall ht.2.le).trans hB
  have hpos' : 0 < (t ^ (finrank ℝ E - 1))⁻¹ * ∫ x in ball c t, Δ u x := by
    refine mul_pos (inv_pos.mpr (pow_pos ht.1 _)) ?_
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun x hx =>
        (hpos x (htO (ball_subset_closedBall hx))).le)
      ((((hu.continuousOn_laplacian hO).mono htO).integrableOn_compact
        (isCompact_closedBall c t)).mono_set ball_subset_closedBall),
      inter_eq_right.mpr (show ball c t ⊆ Function.support (Δ u) from fun x hx =>
        (hpos x (htO (ball_subset_closedBall hx))).ne')]
    exact measure_ball_pos volume c ht.1
  rw [hslope, lt_div_iff₀ (sub_pos.mpr hr), zero_mul, sphericalMean_zero] at hpos'
  linarith

/-- **Strict sub-mean-value inequality on spheres** for strictly subharmonic functions:
`0 < Δu` on `O ⊇ closedBall c r` gives `u c < ⨍_{S(c,r)} u dσ` for `0 < r`. -/
theorem lt_sphere_average_of_laplacian_pos [Nontrivial E] {O : Set E} (hO : IsOpen O) {c : E}
    {r : ℝ} (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hpos : ∀ x ∈ O, 0 < Δ u x) (hr : 0 < r) :
    u c < ⨍ x in sphere c r, u x ∂μHE[finrank ℝ E - 1] := by
  rw [setAverage_sphere_eq_sphericalMean u c hr,
    lt_inv_mul_iff₀ (measureReal_sphere_pos (0 : E) one_pos), mul_comm]
  exact lt_sphericalMean_of_laplacian_pos hO hB hu hpos hr

end Subharmonic

section SquareBound

open MeasureTheory Measure Set Metric
open scoped Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ(f²) ≥ 0` at `x` whenever `f` is `C²` at `x` and `f(x) Δf(x) ≥ 0`. -/
theorem laplacian_sq_nonneg_of_mul_laplacian_nonneg {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hsub : 0 ≤ f x * Δ f x) : 0 ≤ Δ (fun y => f y ^ 2) x := by
  rw [laplacian_sq hf]
  nlinarith [sq_nonneg ‖gradient f x‖]

/-- **Sub-mean-value bound for `f²`**: if `B(c,r) ⊆ O`, `f ∈ C²(O)`, `f Δf ≥ 0` on `O` and `f` is
continuous on the closed ball, then `f(c)² ≤ ⨍_{B(c,r)} f²`. -/
theorem sq_le_ball_average_of_mul_laplacian_nonneg {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ}
    (hr : 0 < r) (hB : ball c r ⊆ O) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f O)
    (hsub : ∀ x ∈ O, 0 ≤ f x * Δ f x) (hcont : ContinuousOn f (closedBall c r)) :
    f c ^ 2 ≤ ⨍ x in ball c r, f x ^ 2 :=
  subharmonic_le_ball_average (u := fun y => f y ^ 2) hO hB (hf.pow 2)
    (fun x hx => laplacian_sq_nonneg_of_mul_laplacian_nonneg (hf.contDiffAt (hO.mem_nhds hx))
      (hsub x hx)) (hcont.pow 2) hr

/-- **Interior bound on a larger set**: with `B(c,r) ⊆ B ⊆ O` and `f²` integrable on `B`,
`f(c)² ≤ |B(c,r)|⁻¹ ∫_B f²`. -/
theorem sq_le_of_mul_laplacian_nonneg_of_ball_subset {O B : Set E} (hO : IsOpen O) {c : E} {r : ℝ}
    (hr : 0 < r) (hball : ball c r ⊆ B) (hBO : B ⊆ O) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f O)
    (hsub : ∀ x ∈ O, 0 ≤ f x * Δ f x) (hcont : ContinuousOn f (closedBall c r))
    (hint : IntegrableOn (fun x => f x ^ 2) B) :
    f c ^ 2 ≤ ((volume : Measure E).real (ball c r))⁻¹ * ∫ x in B, f x ^ 2 := by
  have h1 := sq_le_ball_average_of_mul_laplacian_nonneg hO hr (hball.trans hBO) hf hsub hcont
  rw [setAverage_eq, smul_eq_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hint
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x)) (Filter.Eventually.of_forall hball))
    (inv_nonneg.mpr measureReal_nonneg))

/-- **Interior `L^∞` bound for `Δf = f` on the unit ball**: if `f ∈ C²(B₁)` solves `Δf = f` in
`B₁ = B(0,1)` and `f² ∈ L¹(B₁)`, then `f(x)² ≤ |B_{1/4}|⁻¹ ∫_{B₁} f²` for every `x ∈ B_{1/2}`,
where `|B_{1/4}|` is the volume of a ball of radius `1/4` (a constant depending only on `E`). -/
theorem sq_le_of_laplacian_eq_self_unitBall {f : E → ℝ} (hf : ContDiffOn ℝ 2 f (ball (0 : E) 1))
    (hpde : ∀ x ∈ ball (0 : E) 1, Δ f x = f x)
    (hint : IntegrableOn (fun x => f x ^ 2) (ball (0 : E) 1)) :
    ∀ x ∈ ball (0 : E) (1 / 2), f x ^ 2 ≤
      ((volume : Measure E).real (ball (0 : E) (1 / 4)))⁻¹ * ∫ y in ball (0 : E) 1, f y ^ 2 := by
  intro x hx
  have hx' := mem_ball.mp hx
  have h := sq_le_of_mul_laplacian_nonneg_of_ball_subset (c := x) isOpen_ball
    (by norm_num : (0 : ℝ) < 1 / 4) (ball_subset_ball' (by linarith)) subset_rfl hf
    (fun y hy => by rw [hpde y hy]; exact mul_self_nonneg _)
    (hf.continuousOn.mono (closedBall_subset_ball' (by linarith))) hint
  rwa [measureReal_def, Measure.addHaar_ball_center, ← measureReal_def] at h

end SquareBound

end PDEResLib.Laplace
