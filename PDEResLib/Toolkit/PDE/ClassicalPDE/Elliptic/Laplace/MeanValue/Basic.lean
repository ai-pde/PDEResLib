import PDEResLib.Toolkit.Calculus.Integration.ParametricSetIntegral
import PDEResLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Sphere
import PDEResLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic

/-!
# The mean value property for harmonic and subharmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n`, `Δ` Mathlib's Laplacian
and `σ = μHE[n - 1]` the surface measure on spheres. For `u` of class `C²` on an open set `O`:

## Main results

* `PDEResLib.Laplace.sphericalMean`: the unnormalised spherical mean
  `ψ(r) = ∫_{S(0,1)} u(c + r ω) dσ(ω)`, with `⨍_{S(c,r)} u dσ = ψ(r) / σ(S(0,1))`
  (`PDEResLib.Laplace.setAverage_sphere_eq_sphericalMean`);
  `PDEResLib.Laplace.hasDerivAt_sphericalMean`, `PDEResLib.Laplace.integral_fderiv_sphere_eq`,
  `PDEResLib.Laplace.hasDerivAt_sphericalMean_laplacian`: `ψ'(r) = r^{1-n} ∫_{B(c,r)} Δu`
  (Gauss's theorem on balls).
* `PDEResLib.Laplace.mean_value_sphere`, `PDEResLib.Laplace.mean_value_ball`: the **mean value
  property** `u c = ⨍_{S(c,r)} u dσ = ⨍_{B(c,r)} u` for harmonic `u`.
* `PDEResLib.Laplace.sphericalMean_mono_of_subharmonic`,
  `PDEResLib.Laplace.subharmonic_le_sphere_average`,
  `PDEResLib.Laplace.subharmonic_le_ball_average`: the **sub-mean-value inequalities** for
  `0 ≤ Δu`.
* `PDEResLib.Laplace.laplacian_nonpos_of_sphere_average_le`,
  `PDEResLib.Laplace.laplacian_eq_zero_of_mean_value`: the converse, `Δu(x) ≤ 0` if the means of
  `u` over small spheres around `x` are at most `u x`, and a `C²` function with the spherical mean
  value property on small spheres is harmonic.

## Implementation notes

The sphere forms come first: `ψ` is differentiated under the integral sign and `ψ'` is identified
by the divergence theorem on balls (`HasCkBoundary.setIntegral_laplacian_eq_inner_gradient`). The
ball forms follow by polar coordinates (`setIntegral_ball_eq_integral_Ioo_integral_sphere`); they
only need `ball c r ⊆ O` and continuity of `u` on `closedBall c r`, and hold also for `E = 0`.
-/

open MeasureTheory Measure Set Filter Metric Module Topology InnerProductSpace
open scoped ENNReal RealInnerProductSpace Laplacian

noncomputable section

namespace PDEResLib.Laplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A closed ball inside an open set lies in a slightly larger closed ball inside the set. -/
theorem exists_closedBall_subset [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O : Set E} (hO : IsOpen O) {c : E} {R : ℝ}
    (hR : 0 ≤ R) (hO' : closedBall c R ⊆ O) : ∃ R' : ℝ, R < R' ∧ closedBall c R' ⊆ O := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c R).exists_cthickening_subset_open hO hO'
  exact ⟨δ + R, by linarith, by rwa [← cthickening_closedBall hδ.le hR c]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- Points `c + t • ω` with `‖ω‖ = 1` and `|t| ≤ R` lie in `closedBall c R`. -/
theorem add_smul_mem_closedBall [NormedSpace ℝ E] (c : E) {ω : E} (hω : ω ∈ sphere (0 : E) 1)
    {t R : ℝ} (ht : |t| ≤ R) : c + t • ω ∈ closedBall c R := by
  rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    mem_sphere_zero_iff_norm.mp hω, mul_one]

/-! ### The spherical mean and its derivative -/

variable (u : E → ℝ) (c : E) in
/-- The unnormalised spherical mean `ψ(r) = ∫_{S(0,1)} u(c + r ω) dσ(ω)`. -/
def sphericalMean (r : ℝ) : ℝ :=
  ∫ ω in sphere (0 : E) 1, u (c + r • ω) ∂μHE[finrank ℝ E - 1]

omit [FiniteDimensional ℝ E] in
/-- `∫_{S(c,r)} u dσ = rⁿ⁻¹ ψ(r)`. -/
theorem setIntegral_sphere_eq_sphericalMean (u : E → ℝ) (c : E) {r : ℝ} (hr : 0 < r) :
    ∫ x in sphere c r, u x ∂μHE[finrank ℝ E - 1] = r ^ (finrank ℝ E - 1) * sphericalMean u c r :=
  setIntegral_sphere_eq_smul _ c hr u

omit [FiniteDimensional ℝ E] in
/-- `ψ(0) = u(c) σ(S(0,1))`. -/
theorem sphericalMean_zero (u : E → ℝ) (c : E) :
    sphericalMean u c 0 = u c * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) := by
  simp only [sphericalMean, zero_smul, add_zero, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Differentiation of the spherical mean under the integral sign**: if `u` is `C¹` on an open
set containing `closedBall c R` and `|r| < R`, then `ψ'(r) = ∫_{S(0,1)} Du(c + r ω) ω dσ(ω)`. -/
theorem hasDerivAt_sphericalMean {O : Set E} (hO : IsOpen O) {c : E} {R : ℝ}
    (hO' : closedBall c R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u O) {r : ℝ} (hr : |r| < R) :
    HasDerivAt (sphericalMean u c)
      (∫ ω in sphere (0 : E) 1, fderiv ℝ u (c + r • ω) ω ∂μHE[finrank ℝ E - 1]) r := by
  have hmem : MapsTo (fun p : E × ℝ ↦ c + p.2 • p.1) (sphere 0 1 ×ˢ Ioo (-R) R) O :=
    fun p hp ↦ hO' (add_smul_mem_closedBall c hp.1 (abs_lt.mpr hp.2).le)
  have hφ : Continuous fun p : E × ℝ ↦ c + p.2 • p.1 := by fun_prop
  refine ParametricIntegral.hasDerivAt_setIntegral_of_continuousOn_of_isOpen
    (f := fun ω t ↦ u (c + t • ω)) (f' := fun ω t ↦ fderiv ℝ u (c + t • ω) ω)
    (isCompact_sphere 0 1) subset_rfl isClosed_sphere.measurableSet
    (euclideanHausdorffMeasure_sphere_lt_top 0 one_pos).ne isOpen_Ioo
    (hu.continuousOn.comp hφ.continuousOn hmem)
    (((hu.continuousOn_fderiv_of_isOpen hO le_rfl).comp hφ.continuousOn hmem).clm_apply
      continuousOn_fst) (fun ω hω t ht ↦ ?_) (abs_lt.mp hr)
  have hlin : HasDerivAt (fun t : ℝ ↦ c + t • ω) ω t := by
    simpa using ((hasDerivAt_id t).smul_const ω).const_add c
  exact ((hu.contDiffAt (hO.mem_nhds (hmem (x := (ω, t)) ⟨hω, ht⟩))).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t hlin

/-- **The derivative of the spherical mean is the mean of the Laplacian** (Gauss's theorem on
`ball c r`): `∫_{S(0,1)} Du(c + r ω) ω dσ(ω) = r^{1-n} ∫_{B(c,r)} Δu` for `0 < r`. -/
theorem integral_fderiv_sphere_eq {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ} (hr : 0 < r)
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) :
    ∫ ω in sphere (0 : E) 1, fderiv ℝ u (c + r • ω) ω ∂μHE[finrank ℝ E - 1] =
      (r ^ (finrank ℝ E - 1))⁻¹ * ∫ x in ball c r, Δ u x := by
  have h := (hasCkBoundary_ball c r 1).setIntegral_laplacian_eq_inner_gradient isBounded_ball hO
    (by rwa [closure_ball c hr.ne']) hu
  rw [boundaryMeasure_ball c hr.ne'] at h
  have h2 : ∫ x in sphere c r, ⟪gradient u x, outwardNormal (ball c r) x⟫ ∂μHE[finrank ℝ E - 1] =
      ∫ x in sphere c r, fderiv ℝ u x (r⁻¹ • (x - c)) ∂μHE[finrank ℝ E - 1] :=
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ by
      rw [outwardNormal_ball hr hx, gradient, toDual_symm_apply]
  rw [h, h2, setIntegral_sphere_eq_smul _ c hr, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun ω _ ↦ ?_
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The spherical mean of a `C¹` function is continuous on `[a, b]` for `0 ≤ a` and `b < R`. -/
theorem continuousOn_sphericalMean {O : Set E} (hO : IsOpen O) {c : E} {R : ℝ}
    (hO' : closedBall c R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u O) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b < R) : ContinuousOn (sphericalMean u c) (Icc a b) := fun t ht ↦
  (hasDerivAt_sphericalMean hO hO' hu (by rw [abs_of_nonneg (ha.trans ht.1)]; linarith [ht.2])
    ).continuousAt.continuousWithinAt

/-- **Derivative of the spherical mean**: if `u` is `C²` on an open set containing
`closedBall c R` and `0 < t < R`, then `ψ'(t) = t^{1-n} ∫_{B(c,t)} Δu`. -/
theorem hasDerivAt_sphericalMean_laplacian {O : Set E} (hO : IsOpen O) {c : E} {R : ℝ}
    (hO' : closedBall c R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {t : ℝ} (ht : 0 < t)
    (htR : t < R) : HasDerivAt (sphericalMean u c)
      ((t ^ (finrank ℝ E - 1))⁻¹ * ∫ x in ball c t, Δ u x) t := by
  rw [← integral_fderiv_sphere_eq hO ht ((closedBall_subset_closedBall htR.le).trans hO') hu]
  exact hasDerivAt_sphericalMean hO hO' (hu.of_le (by norm_num)) (by rwa [abs_of_pos ht])

/-! ### The mean value property -/

/-- **Monotonicity of spherical means of subharmonic functions**: if `0 ≤ Δu` on `O` and
`closedBall c R ⊆ O`, then `ψ` is nondecreasing on `[0, R]`. -/
theorem sphericalMean_mono_of_subharmonic {O : Set E} (hO : IsOpen O) {c : E} {R : ℝ}
    (hO' : closedBall c R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hsub : ∀ x ∈ O, 0 ≤ Δ u x) {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ R) :
    sphericalMean u c r₁ ≤ sphericalMean u c r₂ := by
  obtain ⟨R', hRR', hO''⟩ := exists_closedBall_subset hO (h₁.trans (h₁₂.trans h₂)) hO'
  rcases h₁₂.eq_or_lt with heq | hlt
  · rw [heq]
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (sphericalMean u c) _ hlt
    (continuousOn_sphericalMean hO hO'' (hu.of_le (by norm_num)) h₁ (h₂.trans_lt hRR'))
    fun t ht ↦ hasDerivAt_sphericalMean_laplacian hO hO'' hu (h₁.trans_lt ht.1)
      (by linarith [ht.2])
  have hpos : 0 ≤ (t ^ (finrank ℝ E - 1))⁻¹ * ∫ x in ball c t, Δ u x :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (h₁.trans ht.1.le) _))
      (setIntegral_nonneg isOpen_ball.measurableSet fun x hx ↦ hsub x
        (hO' (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [ht.2])) hx)))
  rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos
  linarith

/-- The spherical mean of a harmonic function is constant: `ψ(r) = u(c) σ(S(0,1))`. -/
theorem sphericalMean_eq_of_harmonic {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ}
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) (hr : 0 ≤ r) :
    sphericalMean u c r = u c * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) := by
  have hle := sphericalMean_mono_of_subharmonic hO hB hu (fun x hx ↦ (hharm x hx).ge) le_rfl hr
    le_rfl
  have hge := sphericalMean_mono_of_subharmonic hO hB (u := -u) hu.neg
    (fun x hx ↦ by rw [laplacian_neg, Pi.neg_apply, hharm x hx, neg_zero]) le_rfl hr le_rfl
  simp only [sphericalMean, Pi.neg_apply, integral_neg, neg_le_neg_iff] at hge
  rw [← sphericalMean_zero]
  exact le_antisymm hge hle

omit [FiniteDimensional ℝ E] in
/-- `⨍_{S(c,r)} u dσ = σ(S(0,1))⁻¹ ψ(r)`. -/
theorem setAverage_sphere_eq_sphericalMean (u : E → ℝ) (c : E) {r : ℝ} (hr : 0 < r) :
    ⨍ x in sphere c r, u x ∂μHE[finrank ℝ E - 1] =
      ((μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1))⁻¹ * sphericalMean u c r := by
  rw [setAverage_eq, setIntegral_sphere_eq_sphericalMean u c hr, measureReal_sphere_eq_mul _ c hr,
    smul_eq_mul, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- **Mean value property on spheres**: if `u` is `C²` and harmonic on an open set containing
`closedBall c r`, `r > 0`, then `u c = ⨍_{S(c,r)} u dσ`. -/
theorem mean_value_sphere [Nontrivial E] {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ}
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) (hr : 0 < r) :
    u c = ⨍ x in sphere c r, u x ∂μHE[finrank ℝ E - 1] := by
  rw [setAverage_sphere_eq_sphericalMean u c hr, sphericalMean_eq_of_harmonic hO hB hu hharm hr.le,
    mul_comm, mul_assoc, mul_inv_cancel₀ (measureReal_sphere_pos 0 one_pos).ne', mul_one]

/-- **Sub-mean-value inequality on spheres**: if `u` is `C²` with `0 ≤ Δu` on an open set
containing `closedBall c r`, `r > 0`, then `u c ≤ ⨍_{S(c,r)} u dσ`. -/
theorem subharmonic_le_sphere_average [Nontrivial E] {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ}
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hsub : ∀ x ∈ O, 0 ≤ Δ u x) (hr : 0 < r) :
    u c ≤ ⨍ x in sphere c r, u x ∂μHE[finrank ℝ E - 1] := by
  have hσ := measureReal_sphere_pos (0 : E) one_pos
  have hmono := sphericalMean_mono_of_subharmonic hO hB hu hsub le_rfl hr.le le_rfl
  rw [sphericalMean_zero] at hmono
  rw [setAverage_sphere_eq_sphericalMean u c hr, le_inv_mul_iff₀ hσ, mul_comm]
  exact hmono

/-- `∫_{B(c,r)} (u - u c) = ∫_{(0,r)} ∫_{S(c,ρ)} (u - u c) dσ dρ`, with each inner integral equal to
`σ(S(c,ρ)) (⨍_{S(c,ρ)} u - u c)`. -/
private theorem setIntegral_ball_sub_eq [Nontrivial E] {c : E} {r : ℝ} {u : E → ℝ}
    (hcont : ContinuousOn u (closedBall c r)) :
    ∫ x in ball c r, (u x - u c) = ∫ ρ in Ioo 0 r,
      (μHE[finrank ℝ E - 1] : Measure E).real (sphere c ρ) *
        (⨍ x in sphere c ρ, u x ∂μHE[finrank ℝ E - 1] - u c) := by
  rw [setIntegral_ball_eq_integral_Ioo_integral_sphere c (f := fun x ↦ u x - u c)
    ((hcont.sub continuousOn_const).integrableOn_compact (isCompact_closedBall c r)
      |>.mono_set ball_subset_closedBall)]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have hS : ContinuousOn u (sphere c ρ) :=
    hcont.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le))
  rw [integral_sub (integrableOn_sphere_of_continuousOn c hρ.1 hS)
    (integrableOn_const (euclideanHausdorffMeasure_sphere_lt_top c hρ.1).ne), setIntegral_const,
    ← measure_smul_setAverage _ (euclideanHausdorffMeasure_sphere_lt_top c hρ.1).ne, smul_eq_mul,
    smul_eq_mul, mul_sub]

/-- `⨍_{B(c,r)} u - u c = vol(B(c,r))⁻¹ ∫_{B(c,r)} (u - u c)`. -/
private theorem setAverage_ball_sub {c : E} {r : ℝ} (hr : 0 < r) {u : E → ℝ}
    (hcont : ContinuousOn u (closedBall c r)) :
    (⨍ x in ball c r, u x) - u c = ((volume : Measure E).real (ball c r))⁻¹ *
      ∫ x in ball c r, (u x - u c) := by
  have hvol : 0 < (volume : Measure E).real (ball c r) :=
    ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  rw [integral_sub ((hcont.integrableOn_compact (isCompact_closedBall c r)).mono_set
    ball_subset_closedBall) (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
    setAverage_eq, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hvol.ne',
    one_mul]

/-- On a trivial space, ball averages are point values. -/
private theorem setAverage_ball_of_subsingleton [Subsingleton E] (c : E) {r : ℝ} (hr : 0 < r)
    (u : E → ℝ) : ⨍ x in ball c r, u x = u c := by
  simp_rw [show ∀ x, u x = u c from fun x ↦ by rw [Subsingleton.elim x c]]
  exact setAverage_const (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne _

/-- **Mean value property on balls**: if `u` is `C²` and harmonic on an open set containing
`ball c r` and continuous on `closedBall c r`, `r > 0`, then `u c = ⨍_{B(c,r)} u`. -/
theorem mean_value_ball {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ} (hB : ball c r ⊆ O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) (hharm : ∀ x ∈ O, Δ u x = 0)
    (hcont : ContinuousOn u (closedBall c r)) (hr : 0 < r) :
    u c = ⨍ x in ball c r, u x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (setAverage_ball_of_subsingleton c hr u).symm
  rw [eq_comm, ← sub_eq_zero, setAverage_ball_sub hr hcont, setIntegral_ball_sub_eq hcont]
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_)
  rw [← mean_value_sphere hO ((closedBall_subset_ball hρ.2).trans hB) hu hharm hρ.1, sub_self,
    mul_zero]

/-- **Sub-mean-value inequality on balls**: if `u` is `C²` with `0 ≤ Δu` on an open set containing
`ball c r` and continuous on `closedBall c r`, `r > 0`, then `u c ≤ ⨍_{B(c,r)} u`. -/
theorem subharmonic_le_ball_average {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ}
    (hB : ball c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) (hsub : ∀ x ∈ O, 0 ≤ Δ u x)
    (hcont : ContinuousOn u (closedBall c r)) (hr : 0 < r) :
    u c ≤ ⨍ x in ball c r, u x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (setAverage_ball_of_subsingleton c hr u).ge
  rw [← sub_nonneg, setAverage_ball_sub hr hcont, setIntegral_ball_sub_eq hcont]
  refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦ mul_nonneg measureReal_nonneg ?_)
  exact sub_nonneg.mpr
    (subharmonic_le_sphere_average hO ((closedBall_subset_ball hρ.2).trans hB) hu hsub hρ.1)

/-! ### The converse: the mean value property forces harmonicity -/

/-- **Super-mean-value inequalities force `Δu ≤ 0`**: if `u` is `C²` on the open set `O ∋ x` and
`⨍_{S(x,r)} u dσ ≤ u x` for all small `r > 0`, then `Δu(x) ≤ 0`. Otherwise `Δu > 0` on a ball
around `x`, and the spherical means of `u` are strictly increasing there. -/
theorem laplacian_nonpos_of_sphere_average_le [Nontrivial E] {O : Set E} (hO : IsOpen O)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O) {x : E} (hx : x ∈ O) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ r, 0 < r → r < ε → ⨍ y in sphere x r, u y ∂μHE[finrank ℝ E - 1] ≤ u x) :
    Δ u x ≤ 0 := by
  by_contra! hpos
  have hlap := hu.continuousOn_laplacian hO
  obtain ⟨R, hR, hRO⟩ := nhds_basis_closedBall.mem_iff.1 ((hO.eventually_mem hx).and
    ((hlap.continuousAt (hO.mem_nhds hx)).eventually_const_lt hpos))
  have hB : closedBall x R ⊆ O := fun y hy ↦ (hRO hy).1
  obtain ⟨r, hr, hrR⟩ := exists_between (lt_min hR hε)
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (sphericalMean u x) _ hr
    (continuousOn_sphericalMean hO hB (hu.of_le (by norm_num)) le_rfl (lt_min_iff.1 hrR).1)
    fun t ht ↦ hasDerivAt_sphericalMean_laplacian hO hB hu ht.1
      (ht.2.trans (lt_min_iff.1 hrR).1)
  have hsub : ball x t ⊆ closedBall x R := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (ht.2.trans (lt_min_iff.1 hrR).1).le)
  have hint : 0 < ∫ y in ball x t, Δ u y := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_ball
      fun y hy ↦ (hRO (hsub hy)).2.le) (((hlap.mono hB).integrableOn_compact
        (isCompact_closedBall x R)).mono_set hsub)).2 ?_
    rw [inter_eq_right.2 fun y hy ↦ (hRO (hsub hy)).2.ne']
    exact measure_ball_pos volume x ht.1
  have hmean := h r hr (lt_min_iff.1 hrR).2
  rw [setAverage_sphere_eq_sphericalMean u x hr,
    inv_mul_le_iff₀ (measureReal_sphere_pos (0 : E) one_pos), mul_comm, ← sphericalMean_zero]
    at hmean
  have hle : (sphericalMean u x r - sphericalMean u x 0) / (r - 0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hmean) (by linarith)
  exact (mul_pos (inv_pos.2 (pow_pos ht.1 _)) hint).not_ge (hslope.trans_le hle)

/-- **Converse of the mean value property**: a `C²` function on an open set `O` with the spherical
mean value property on all small spheres around every point of `O` is harmonic on `O`. -/
theorem laplacian_eq_zero_of_mean_value [Nontrivial E] {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hmv : ∀ x ∈ O, ∃ ε > 0, ∀ r, 0 < r → r < ε →
      u x = ⨍ y in sphere x r, u y ∂μHE[finrank ℝ E - 1]) :
    ∀ x ∈ O, Δ u x = 0 := by
  intro x hx
  obtain ⟨ε, hε, hmvx⟩ := hmv x hx
  refine le_antisymm (laplacian_nonpos_of_sphere_average_le hO hu hx hε fun r hr hrε ↦
    (hmvx r hr hrε).ge) ?_
  have h := laplacian_nonpos_of_sphere_average_le (u := -u) hO hu.neg hx hε fun r hr hrε ↦
    ((average_neg _ u).trans (congrArg _ (hmvx r hr hrε).symm)).le
  rwa [laplacian_neg, Pi.neg_apply, neg_nonpos] at h

end PDEResLib.Laplace
