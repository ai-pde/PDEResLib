import PDEResearchLib.Toolkit.FunctionSpaces.Sobolev.Domains.Boundary.Sphere
import PDEResearchLib.Toolkit.PDE.ClassicalPDE.Elliptic.Laplace.Operator.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Average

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
* `PDEResLib.Laplace.laplacian_eq_zero_of_mean_value`: the converse, a `C²` function with the
  spherical mean value property on small spheres is harmonic.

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

omit [MeasurableSpace E] [BorelSpace E] in
/-- A closed ball inside an open set lies in a slightly larger closed ball inside the set. -/
theorem exists_closedBall_subset {O : Set E} (hO : IsOpen O) {c : E} {R : ℝ}
    (hR : 0 ≤ R) (hO' : closedBall c R ⊆ O) : ∃ R' : ℝ, R < R' ∧ closedBall c R' ⊆ O := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall c R).exists_cthickening_subset_open hO hO'
  exact ⟨δ + R, by linarith, by rwa [← cthickening_closedBall hδ.le hR c]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Points `c + t • ω` with `‖ω‖ = 1` and `|t| ≤ R` lie in `closedBall c R`. -/
theorem add_smul_mem_closedBall (c : E) {ω : E} (hω : ω ∈ sphere (0 : E) 1)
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
  haveI := isFiniteMeasure_restrict_sphere (0 : E) one_pos
  obtain ⟨hr1, hr2⟩ := abs_lt.mp hr
  have hS : MeasurableSet (sphere (0 : E) 1) := isClosed_sphere.measurableSet
  have hmem : ∀ t ∈ Ioo (-R) R, ∀ ω ∈ sphere (0 : E) 1, c + t • ω ∈ O :=
    fun t ht ω hω => hO' (add_smul_mem_closedBall c hω (abs_lt.mpr ht).le)
  have hfd : ContinuousOn (fderiv ℝ u) O := hu.continuousOn_fderiv_of_isOpen hO le_rfl
  have hφ : ∀ t : ℝ, Continuous (fun ω : E => c + t • ω) := fun t => by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn (hfd.mono hO')
  have hs : Ioo (-R) R ∈ 𝓝 r := Ioo_mem_nhds hr1 hr2
  have hF_meas : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (fun ω : E => u (c + t • ω))
      ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1)) := by
    filter_upwards [hs] with t ht
    exact (hu.continuousOn.comp (hφ t).continuousOn fun ω hω => hmem t ht ω hω
      ).aestronglyMeasurable hS
  have hF_int : Integrable (fun ω : E => u (c + r • ω))
      ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1)) :=
    integrableOn_sphere_of_continuousOn 0 one_pos
      (hu.continuousOn.comp (hφ r).continuousOn fun ω hω => hmem r ⟨hr1, hr2⟩ ω hω)
  have hF'_meas : AEStronglyMeasurable (fun ω : E => fderiv ℝ u (c + r • ω) ω)
      ((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1)) :=
    ((hfd.comp (hφ r).continuousOn fun ω hω => hmem r ⟨hr1, hr2⟩ ω hω).clm_apply
      continuousOn_id).aestronglyMeasurable hS
  have h_bound : ∀ᵐ ω ∂((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1)),
      ∀ t ∈ Ioo (-R) R, ‖fderiv ℝ u (c + t • ω) ω‖ ≤ C := by
    refine ae_restrict_of_forall_mem hS fun ω hω t ht => ?_
    calc ‖fderiv ℝ u (c + t • ω) ω‖ ≤ ‖fderiv ℝ u (c + t • ω)‖ * ‖ω‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ u (c + t • ω)‖ := by rw [mem_sphere_zero_iff_norm.mp hω, mul_one]
      _ ≤ C := hC _ (add_smul_mem_closedBall c hω (abs_lt.mpr ht).le)
  have h_diff : ∀ᵐ ω ∂((μHE[finrank ℝ E - 1] : Measure E).restrict (sphere 0 1)),
      ∀ t ∈ Ioo (-R) R,
        HasDerivAt (fun t' : ℝ => u (c + t' • ω)) (fderiv ℝ u (c + t • ω) ω) t := by
    refine ae_restrict_of_forall_mem hS fun ω hω t ht => ?_
    have hlin : HasDerivAt (fun t' : ℝ => c + t' • ω) ω t := by
      simpa using ((hasDerivAt_id t).smul_const ω).const_add c
    exact ((hu.contDiffAt (hO.mem_nhds (hmem t ht ω hω))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t hlin
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    (integrable_const C) h_diff).2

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
    setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx => by
      rw [outwardNormal_ball hr hx, gradient, toDual_symm_apply]
  rw [h, h2, setIntegral_sphere_eq_smul _ c hr, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  refine setIntegral_congr_fun isClosed_sphere.measurableSet fun ω _ => ?_
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The spherical mean of a `C¹` function is continuous on `[a, b]` for `0 ≤ a` and `b < R`. -/
theorem continuousOn_sphericalMean {O : Set E} (hO : IsOpen O) {c : E} {R : ℝ}
    (hO' : closedBall c R ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 1 u O) {a b : ℝ} (ha : 0 ≤ a)
    (hb : b < R) : ContinuousOn (sphericalMean u c) (Icc a b) := fun t ht =>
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
    fun t ht => hasDerivAt_sphericalMean_laplacian hO hO'' hu (h₁.trans_lt ht.1)
      (by linarith [ht.2])
  have hpos : 0 ≤ (t ^ (finrank ℝ E - 1))⁻¹ * ∫ x in ball c t, Δ u x :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (h₁.trans ht.1.le) _))
      (setIntegral_nonneg isOpen_ball.measurableSet fun x hx => hsub x
        (hO' (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [ht.2])) hx)))
  rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hpos
  linarith

/-- The spherical mean of a harmonic function is constant: `ψ(r) = u(c) σ(S(0,1))`. -/
theorem sphericalMean_eq_of_harmonic {O : Set E} (hO : IsOpen O) {c : E} {r : ℝ}
    (hB : closedBall c r ⊆ O) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u O)
    (hharm : ∀ x ∈ O, Δ u x = 0) (hr : 0 ≤ r) :
    sphericalMean u c r = u c * (μHE[finrank ℝ E - 1] : Measure E).real (sphere 0 1) := by
  have hle := sphericalMean_mono_of_subharmonic hO hB hu (fun x hx => (hharm x hx).ge) le_rfl hr
    le_rfl
  have hge := sphericalMean_mono_of_subharmonic hO hB (u := -u) hu.neg
    (fun x hx => by rw [laplacian_neg, Pi.neg_apply, hharm x hx, neg_zero]) le_rfl hr le_rfl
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
  rw [setIntegral_ball_eq_integral_Ioo_integral_sphere c (f := fun x => u x - u c)
    ((hcont.sub continuousOn_const).integrableOn_compact (isCompact_closedBall c r)
      |>.mono_set ball_subset_closedBall)]
  refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ => ?_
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
  simp_rw [show ∀ x, u x = u c from fun x => by rw [Subsingleton.elim x c]]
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
  refine mul_eq_zero_of_right _ (setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => ?_)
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
    (setIntegral_nonneg measurableSet_Ioo fun ρ hρ => mul_nonneg measureReal_nonneg ?_)
  exact sub_nonneg.mpr
    (subharmonic_le_sphere_average hO ((closedBall_subset_ball hρ.2).trans hB) hu hsub hρ.1)

/-! ### The converse: the mean value property forces harmonicity -/

/-- **Converse of the mean value property**: a `C²` function on an open set `O` with the spherical
mean value property on all small spheres around every point of `O` is harmonic on `O`. -/
theorem laplacian_eq_zero_of_mean_value [Nontrivial E] {O : Set E} (hO : IsOpen O) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u O)
    (hmv : ∀ x ∈ O, ∃ ε > 0, ∀ r, 0 < r → r < ε →
      u x = ⨍ y in sphere x r, u y ∂μHE[finrank ℝ E - 1]) :
    ∀ x ∈ O, Δ u x = 0 := by
  intro x hx
  by_contra hne
  obtain ⟨ε, hε, hmvx⟩ := hmv x hx
  have hlap : ContinuousOn (Δ u) O := hu.continuousOn_laplacian hO
  -- the Laplacian keeps a definite sign near `x`
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp (hlap.continuousAt (hO.mem_nhds hx))) _
      (by positivity : 0 < |Δ u x| / 2))
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.isOpen_iff.mp hO x hx
  set R : ℝ := min (min δ ε₁) ε / 2 with hR_def
  have hR : 0 < R := by positivity
  have hRδ : R < δ := by
    have : min (min δ ε₁) ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hRε₁ : R < ε₁ := by
    have : min (min δ ε₁) ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hRε : R < ε := by
    have : min (min δ ε₁) ε ≤ ε := min_le_right _ _
    linarith
  have hO' : closedBall x R ⊆ O := (closedBall_subset_ball hRε₁).trans hε₁'
  obtain ⟨R', hRR', hO''⟩ := exists_closedBall_subset hO hR.le hO'
  -- the mean value theorem gives a radius where the derivative vanishes
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (sphericalMean u x) _ hR
    (continuousOn_sphericalMean hO hO'' (hu.of_le (by norm_num)) le_rfl hRR')
    fun t ht => hasDerivAt_sphericalMean_laplacian hO hO'' hu ht.1 (by linarith [ht.2])
  have hψ : sphericalMean u x R = sphericalMean u x 0 := by
    have h := hmvx R hR hRε
    rw [setAverage_sphere_eq_sphericalMean u x hR, eq_inv_mul_iff_mul_eq₀
      (measureReal_sphere_pos (0 : E) one_pos).ne'] at h
    rw [sphericalMean_zero, ← h, mul_comm]
  rw [hψ, sub_self, zero_div] at hslope
  have hint0 : ∫ y in ball x t, Δ u y = 0 :=
    (mul_eq_zero.mp hslope).resolve_left (inv_ne_zero (pow_ne_zero _ ht.1.ne'))
  -- but the Laplacian has a definite sign on `ball x t`
  have hint : IntegrableOn (Δ u) (ball x t) :=
    ((hlap.mono ((closedBall_subset_closedBall ht.2.le).trans hO')).integrableOn_compact
      (isCompact_closedBall x t)).mono_set ball_subset_closedBall
  have hvol : 0 < (volume : Measure E).real (ball x t) :=
    ENNReal.toReal_pos (measure_ball_pos volume x ht.1).ne' measure_ball_lt_top.ne
  have hsign : ∀ y ∈ ball x t, |Δ u y - Δ u x| < |Δ u x| / 2 := fun y hy =>
    by simpa [Real.dist_eq] using hδ' (lt_trans (mem_ball.mp hy) (ht.2.trans hRδ))
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hle : ∀ y ∈ ball x t, Δ u y ≤ Δ u x / 2 := fun y hy => by
      have h := (abs_lt.mp (hsign y hy)).2
      rw [abs_of_neg hneg] at h
      linarith
    have := setIntegral_mono_on hint (integrableOn_const measure_ball_lt_top.ne)
      isOpen_ball.measurableSet hle
    rw [hint0, setIntegral_const, smul_eq_mul] at this
    nlinarith
  · have hle : ∀ y ∈ ball x t, Δ u x / 2 ≤ Δ u y := fun y hy => by
      have h := (abs_lt.mp (hsign y hy)).1
      rw [abs_of_pos hpos] at h
      linarith
    have := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint
      isOpen_ball.measurableSet hle
    rw [hint0, setIntegral_const, smul_eq_mul] at this
    nlinarith

end PDEResLib.Laplace
